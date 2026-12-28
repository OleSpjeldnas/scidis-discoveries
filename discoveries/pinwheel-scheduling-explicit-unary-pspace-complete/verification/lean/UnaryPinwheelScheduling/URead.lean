import UnaryPinwheelScheduling.UMachine
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}
open Machine Guard
variable {Q A G : Type} [Indexer Q] [Indexer A] [Indexer G]
variable {p : Γ.X → ℕ}

abbrev wordOf (x : input.X) : Word := x
lemma readWord (m : Map Γ input) {i : Γ.X → ℕ} (hi : R Γ i) :
    KeyR Γ (fun x => ((wordOf (m x))[i x]?).getD false) := by
  obtain ⟨t,ht⟩ := hi
  refine ⟨.get t,fun x => ?_⟩
  rw [ev_get,ht,m.word]
  rfl
lemma inputLetter (m : Map Γ input) (f : Bool → A) {i : Γ.X → ℕ} (hi : R Γ i) :
    KeyR Γ (fun x => ((wordOf (m x)).map f)[i x]?) := by
  apply R.split (hi.lt ((length input).up m))
  · intro Δ u e
    have t := (boolT (readWord m hi)).up u
    apply (t.ite (k (indexKey (some (f true)))) (k (indexKey (some (f false))))).congr
    intro x
    have h : i (u x) < (wordOf (m (u x))).length := e x
    simp only [List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some]
    cases (wordOf (m (u x)))[i (u x)] <;> rfl
  · intro Δ u e
    apply (k 0).congr
    intro x
    have h : (wordOf (m (u x))).length ≤ i (u x) := not_lt.mp (e x)
    simp only [List.getElem?_map,List.getElem?_eq_none h,Option.map_none]
    rfl
variable [DecidableEq Q] [DecidableEq A] [DecidableEq G]
lemma emptyBit {s : ∀ x, Machine.Slot (p x) A} (hs : KeyR Γ s) :
    KeyR Γ (fun x => Machine.bit [] (s x)) := by
  have t := decR (key_eq (constK (none : Option A) (Γ:=Γ)) (sndK hs))
  apply t.congr
  intro x
  simp only [Machine.bit,List.getElem?_nil]
lemma reprR (m : Map Γ input) (M : Program Q A G)
    {v : ∀ x, Machine.Key (p x) Q A G} (hv : KeyR Γ v) :
    KeyR Γ (fun x => Machine.repr (p x) (start M (m x)) (v x)) := by
  apply keyCases hv (fun x a => indexKey (Machine.repr (p x) (start M (m x)) a))
  · intro Δ u y hy
    exact decR (key_eq (constK M.init) hy)
  · intro Δ u y hy
    exact decR (key_eq (inputLetter (m.comp u) M.input (i:=fun x => (y x).1.val) (fstK hy))
      (sndK hy))
  · intro Δ u y hy; exact emptyBit hy
  · intro Δ u y hy; exact emptyBit hy
  · intro Δ u y hy; exact emptyBit hy
variable [Fintype Q] [Fintype A] [Fintype G]
lemma rootR (m : Map Γ input) (M : Program Q A G)
    {v : ∀ x, Vertex (p x) Q A G} (hv : KeyR Γ v) :
    KeyR Γ (fun x => Machine.root (p x) (start M (m x)) (v x)) := by
  apply R.sumCases hv
  · intro Δ u y hy e
    simp only [e]
    exact reprR (m.comp u) M hy
  · intro Δ u y hy e
    simp only [e]
    exact k 0
end Loop.U
#print axioms Loop.U.rootR
