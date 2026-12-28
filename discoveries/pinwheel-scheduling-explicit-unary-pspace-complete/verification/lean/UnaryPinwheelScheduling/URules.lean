import UnaryPinwheelScheduling.UShift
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
variable [Fintype Q] [Fintype A] [Fintype G]
variable [DecidableEq Q] [DecidableEq A] [DecidableEq G]
variable {j : ∀ x, Choice (p x) Q A G}
variable (hp : R Γ p) (hj : KeyR Γ j)
include hp hj

lemma askRows {v : ∀ x, Machine.Key (p x) Q A G} (hv : KeyR Γ v) :
    Rows Γ (fun x => generated (j x) (ask (v x))) := by
  apply (hp.vertices Q A G).pinRows (hp.choices Q A G) hj
  · exact (k 0).pair ((k 0).pair hv)
  · exact boolT (constK true)
lemma testRows (pos : ∀ x, 0 < p x) (o : Obs Q A G) :
    Rows Γ (fun x => reqRows (j x) (Machine.tests (pos x) o)) := by
  unfold Machine.tests
  apply reqCons
  · apply askRows hp hj
    exact (k 0).pair (constK o.1)
  apply reqCons
  · apply askRows hp hj
    exact (k 1).pair ((k 0).pair ((k 0).pair (constK o.2.1)))
  apply reqCons
  · apply askRows hp hj
    exact (k 1).pair ((k 1).pair ((k 0).pair ((k 0).pair (constK o.2.2.1))))
  apply reqCons
  · apply askRows hp hj
    exact (k 1).pair ((k 1).pair ((k 1).pair ((k 0).pair ((k 0).pair (constK o.2.2.2.1)))))
  apply reqCons
  · apply askRows hp hj
    exact (k 1).pair ((k 1).pair ((k 1).pair ((k 1).pair ((k 0).pair (constK o.2.2.2.2)))))
  exact Rows.nil _
lemma writeRows {v : ∀ x, Machine.Key (p x) Q A G} (hv : KeyR Γ v)
    {u : ∀ x, Machine.Source (Machine.Key (p x) Q A G)} (hu : KeyR Γ u) :
    Rows Γ (fun x => generated (j x) (Machine.write (v x) (u x))) := by
  have a := hp.vertices Q A G
  have b := hp.choices Q A G
  apply Rows.sumCases hu
  · intro Δ m y hy e
    simp only [e,Machine.write]
    apply (a.up m).pinRows (b.up m) (j:=fun x => j (m x)) (hj.up m)
    · exact (k 1).pair ((k 0).pair (hv.up m))
    · exact boolT hy
  · intro Δ m y hy e
    simp only [e,Machine.write]
    apply (a.up m).copyRows (b.up m) (j:=fun x => j (m x)) (hj.up m)
    · exact (k 0).pair hy
    · exact (k 0).pair (hv.up m)
lemma bumpRows {i : ∀ x, Fin (ticks (p x) Q A G)} (hi : KeyR Γ i) :
    Rows Γ (fun x => reqRows (j x) (Machine.bump (i x))) := by
  have a := hp.vertices Q A G
  have b := hp.choices Q A G
  unfold Machine.bump
  apply reqCons
  · apply a.pinRows b hj
    · exact (k 0).pair ((k 1).pair hi)
    · exact boolT (constK false)
  apply reqCons
  · apply a.pinRows b hj
    · exact (k 1).pair ((k 1).pair hi)
    · exact boolT (constK true)
  apply reqMap (fin (hp.clockSize Q A G))
  intro Δ m v hv
  have h : Tst Δ (fun x => i (m x) < v x) := (hi.up m).lt hv
  apply Rows.split h
  · intro Θ u e
    simp only [ite_eq_left (e _)]
    apply (a.up (m.comp u)).copyRows (b.up (m.comp u)) (j:=fun x => j (m (u x))) (hj.up (m.comp u))
    · exact (k 1).pair (hv.up u)
    · exact (k 1).pair (hv.up u)
  · intro Θ u e
    simp only [ite_eq_right (e _)]
    exact Rows.nil _
end Loop.U
#print axioms Loop.U.testRows
#print axioms Loop.U.writeRows
#print axioms Loop.U.bumpRows
