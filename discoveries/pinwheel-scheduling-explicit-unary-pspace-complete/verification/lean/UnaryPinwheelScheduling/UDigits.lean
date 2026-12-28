import UnaryPinwheelScheduling.UFlat
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}

def value (l : List ℕ) (i : ℕ) := (l[i]?).getD 0
structure Digits (Γ : Ctx) (l : Γ.X → List ℕ) : Prop where
  len : R Γ (fun x => (l x).length)
  read : ∀ {Δ} (m : Map Δ Γ) {i}, R Δ i → R Δ (fun x => value (l (m x)) (i x))
namespace Digits
variable {l t : Γ.X → List ℕ}
lemma up (h : Digits Γ l) (m : Map Δ Γ) : Digits Δ (fun x => l (m x)) :=
  ⟨h.len.up m,fun u => h.read (m.comp u)⟩
lemma congr (h : Digits Γ l) (e : ∀ x, l x = t x) : Digits Γ t := funext e ▸ h
lemma nil (Γ : Ctx) : Digits Γ (fun _ => []) := by
  refine ⟨k 0,?_⟩
  intro Δ m i hi
  exact (k 0).congr (by simp [value])
lemma cons {a : Γ.X → ℕ} (ha : R Γ a) (h : Digits Γ l) :
    Digits Γ (fun x => a x :: l x) := by
  refine ⟨h.len.add (k 1),?_⟩
  intro Δ m i hi
  apply ((hi.eq (k 0)).ite (ha.up m) (h.read m (hi.sub (k 1)))).congr
  intro x
  cases i x <;> simp [value]
lemma ofValid (hn : R Γ (fun x => (l x).length))
    (p : ∀ {Δ} (m : Map Δ Γ) {i}, R Δ i → (b : ∀ x, i x < (l (m x)).length) →
      R Δ (fun x => (l (m x))[i x]'(b x))) : Digits Γ l := by
  refine ⟨hn,?_⟩
  intro Δ m i hi
  apply R.split (hi.lt (hn.up m))
  · intro Θ u b
    apply (p (m.comp u) (hi.up u) b).congr
    intro x
    simp [value,b x,Map.comp]
  · intro Θ u b
    apply (k 0).congr
    intro x
    simp [value,not_lt.mp (b x)]
end Digits
variable {n t : Γ.X → ℕ}
lemma R.top (hn : R Γ n) : R Γ (fun x => topU (n x)) := ((k 20).mul hn).add (k 10)
lemma R.topV (hn : R Γ n) : R Γ (fun x => UnaryPinwheel.topV (n x)) := hn.top.add (k 10)
lemma R.big (hn : R Γ n) : R Γ (fun x => bigL (n x)) := (k 10).mul hn.topV
lemma R.hour (ht : R Γ t) : R Γ (fun x => 10 * (t x + 1)) := (k 10).mul (ht.add (k 1))
lemma R.normal (hn : R Γ n) (ht : R Γ t) : Tst Γ (fun x => t x ∈ normalSet (n x)) := by
  simp only [mem_normalSet_iff]
  apply (fin ((k 2).mul hn)).ex
  intro Δ m i hi
  exact hi.hour.eq (ht.up m)
lemma R.le {a b : Γ.X → ℕ} (ha : R Γ a) (hb : R Γ b) : Tst Γ (fun x => a x ≤ b x) :=
  (hb.lt ha).not.congr fun _ => not_lt
lemma R.padRows (hn : R Γ n) : Rows Γ (fun x => [baseRow (n x)]) := by
  apply Rows.ofValid (k 1)
  intro Δ m i j hi hj e
  have q : ∀ x, i x = 0 := by simpa using e
  simp only [q,List.getElem_cons_zero,baseRow,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  exact ((hn.up m).normal hj).or ((hj.eq (hn.top.up m)).or (hj.eq (hn.topV.up m)))
lemma R.updateRows (hn : R Γ n) {v : ∀ x, Fin (n x)} (hv : KeyR Γ v) :
    Rows Γ (fun x => UnaryPinwheel.updateRows (v x)) := by
  apply Rows.ofValid ((k 20).congr fun _ => (length_updateRows _).symm)
  intro Δ m i j hi hj e
  simp only [UnaryPinwheel.updateRows,List.getElem_map,List.getElem_range,
    Finset.mem_union,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
  have b := (k 2).mul (hv.up m)
  have a := b.hour
  have w : R Δ (fun x => updateUpper (v (m x)) (i x)) :=
    (hi.le (k 9)).ite ((a.add (k 10)).sub hi)
      ((hi.eq (k 10)).ite (a.add (k 1)) (a.add (hi.sub (k 10))))
  exact (((hj.eq (b.add (k 1)).hour).not).and ((hn.up m).normal hj)).or
    ((hj.eq w).or ((hj.eq (hn.top.up m)).or (hj.eq (hn.topV.up m))))
end Loop.U
