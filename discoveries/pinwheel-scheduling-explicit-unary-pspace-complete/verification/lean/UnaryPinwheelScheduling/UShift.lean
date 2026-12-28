import UnaryPinwheelScheduling.URead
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

variable [DecidableEq Q] [DecidableEq A] [DecidableEq G]
lemma shiftR {D : Γ.X → Type} [∀ x, Indexer (D x)] (hp : R Γ p)
    {s : ∀ x, Machine.Slot (p x) A} (hs : KeyR Γ s)
    (op : Stack.Op A) (f : ∀ x, Machine.Slot (p x) A → D x)
    (hf : ∀ {Δ} (m : Map Δ Γ) (a : ∀ x, Machine.Slot (p (m x)) A),
      KeyR Δ a → KeyR Δ (fun x => f (m x) (a x))) :
    KeyR Γ (fun x => Machine.shift (f x) op (s x)) := by
  have i : R Γ (fun x => (s x).1.val) := fstK hs
  have u := sndK hs
  cases op with
  | same => exact (k 1).pair (hf (.refl _) s hs)
  | push a =>
    apply R.split (i.eq (k 0))
    · intro Δ m e
      simp only [Machine.shift,ite_eq_left (e _)]
      exact (k 0).pair ((decR (key_eq (constK (some a)) u)).up m)
    · intro Δ m e
      simp only [Machine.shift,ite_eq_right (e _)]
      apply R.pair (k 1)
      apply hf m
      exact ((i.up m).sub (k 1)).pair (u.up m)
  | pop =>
    apply R.split ((i.add (k 1)).lt hp)
    · intro Δ m e
      simp only [Machine.shift,dite_eq_left (e _)]
      apply R.pair (k 1)
      apply hf m
      exact ((i.up m).add (k 1)).pair (u.up m)
    · intro Δ m e
      simp only [Machine.shift,dite_eq_right (e _)]
      exact (k 0).pair ((decR (key_eq (constK (none : Option A)) u)).up m)

lemma updateR (hp : R Γ p)
    (a : Q × Stack.Op A × Stack.Op A × Stack.Op G × Stack.Op Unit)
    {v : ∀ x, Machine.Key (p x) Q A G} (hv : KeyR Γ v) :
    KeyR Γ (fun x => Machine.update (p x) a (v x)) := by
  apply keyCases hv (fun x y => indexKey (Machine.update (p x) a y))
  · intro Δ m y hy
    exact (k 0).pair (decR (key_eq (constK a.1) hy))
  · intro Δ m y hy
    simp only [Machine.update]
    apply shiftR (hp.up m) hy
    intro Θ r t ht
    exact (k 1).pair ((k 0).pair ht)
  · intro Δ m y hy
    simp only [Machine.update]
    apply shiftR (hp.up m) hy
    intro Θ r t ht
    exact (k 1).pair ((k 1).pair ((k 0).pair ht))
  · intro Δ m y hy
    simp only [Machine.update]
    apply shiftR (hp.up m) hy
    intro Θ r t ht
    exact (k 1).pair ((k 1).pair ((k 1).pair ((k 0).pair ht)))
  · intro Δ m y hy
    simp only [Machine.update]
    apply shiftR (hp.up m) hy
    intro Θ r t ht
    exact (k 1).pair ((k 1).pair ((k 1).pair ((k 1).pair ht)))
end Loop.U
#print axioms Loop.U.updateR
