import UnaryPinwheelScheduling.URules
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

lemma actionRows (m : Map Γ input) (M : Program Q A G) (o : Obs Q A G)
    {i : ∀ x, Fin (ticks (p x) Q A G)} (hi : KeyR Γ i) :
    Rows Γ (fun x => reqRows (j x) (Machine.body M (m x) o (i x))) := by
  have a := hp.vertices Q A G
  have b := hp.choices Q A G
  unfold Machine.body
  cases M.out o.1 with
  | some r =>
    cases r
    · apply reqCons (a.banRows b hj)
      exact Rows.nil _
    · apply reqMap a
      intro Δ u v hv
      apply (a.up u).pinRows (b.up u) (j:=fun x => j (u x)) (hj.up u)
      · exact (k 1).pair hv
      · exact boolT (rootR (m.comp u) M hv)
  | none =>
    apply reqAppend
    · apply reqMap (hp.keys Q A G)
      intro Δ u v hv
      apply writeRows (hp.up u) (j:=fun x => j (u x)) (hj.up u) hv
      exact updateR (hp.up u) (signal M o) hv
    · exact bumpRows hp hj hi
lemma ruleRows (m : Map Γ input) (M : Program Q A G) (pos : ∀ x, 0 < p x) :
    Rows Γ (fun x => reqRows (j x) (rules M (m x) (pos x) (j x))) := by
  apply Rows.finiteCases (fstK hj)
  intro Δ u o e
  simp only [rules,e]
  have a : KeyR Δ (fun x => j (u x)) := hj.up u
  exact reqAppend (testRows (hp.up u) a (fun x => pos (u x)) o)
    (actionRows (hp.up u) a (m.comp u) M o (sndK a))
omit hj in
theorem boardAux [Nonempty Q] (m : Map Γ input) (M : Program Q A G)
    (pos : ∀ x, 0 < p x) :
    Calendar Γ (fun x => calendarOfCNF (Guard.compile (rules M (m x) (pos x)))) := by
  apply Dom.compiled (hp.vertices Q A G) (hp.choices Q A G)
    (F:=fun x => rules M (m x) (pos x))
  intro Δ u v hv
  exact ruleRows (hp.up u) hv (m.comp u) M (fun x => pos (u x))
omit hp hj in
theorem boardAccess [Nonempty Q] (M : Program Q A G) (c d : ℕ) :
    Calendar input (Loop.board M c d) :=
  boardAux (machineWidth c d) (.refl input) M (pos c d)
end Loop.U

namespace Loop
theorem codeTime : CodeTime := by
  intro Q A G _ _ _ _ _ _ _ _ _ _ M c d
  exact (U.boardAccess M c d).jobCodes

theorem unaryPinwheel_complete : Loop.Complete UnaryPinwheel.PW :=
  sufficient_codes codeTime
end Loop
#print axioms Loop.U.boardAccess
#print axioms Loop.codeTime
#print axioms Loop.unaryPinwheel_complete
