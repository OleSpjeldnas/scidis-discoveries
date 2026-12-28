import UnaryPinwheelScheduling.UResidue
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}
open PolyBridge.Cal PolyBridge.Win PolyBridge.Free
variable {c : Γ.X → PrescribedCalendar}
namespace Calendar
variable (h : Calendar Γ c)
include h

variable {t : Γ.X → ℕ} {j : ∀ x, App (c x)}
lemma tagDiv (ht : R Γ t) : KeyR Γ (fun x => tag (c x) ((t x:ℤ) / U (c x))) := by
  apply (h.tagR (ht.div h.uR)).congr
  intro x
  dsimp only
  rw [Int.natCast_ediv]
lemma codeR (hj : KeyR Γ j) (ht : R Γ t) : KeyR Γ (fun x => code (j x).val (t x)) := by
  apply appCases hj (fun x a => indexKey (code a (t x)))
  · intro Δ m v hv
    apply R.sumCases hv
    · intro Θ u a ha e
      simp only [e]
      exact k 0
    · intro Θ u g hg e
      simp only [e]
      have q := (h.up (m.comp u)).tagDiv (ht.up (m.comp u))
      exact ((k 0).pair (q.pair hg)).add (k 1)
  · intro Δ m i hi
    exact ((k 1).pair (hi.pair ((h.up m).subR (ht.up m)))).add (k 1)

lemma appColR (hj : KeyR Γ j) (ht : R Γ t) : KeyR Γ (fun x => appCol (j x).val (t x)) := by
  apply appCases hj (fun x a => indexKey (appCol a (t x)))
  · intro Δ m v hv
    apply R.sumCases hv
    · intro Θ u a ha e
      simp only [e]
      have p := h.up (m.comp u)
      exact p.oldR (p.rowR (p.tagDiv (ht.up (m.comp u))) ha)
    · intro Θ u g hg e
      simp only [e]
      have p := h.up (m.comp u)
      apply (p.oldR (p.freeR hg ((ht.div h.uR).up (m.comp u)))).congr
      intro x
      dsimp only
      rw [Int.natCast_ediv]
      rfl
  · intro Δ m i hi
    exact hi.add ((h.up m).freeIdxR hi (ht.up m))
lemma phaseR (hj : KeyR Γ j) : R Γ (fun x => (appPhase (j x).val).toNat) := by
  apply appCases hj (fun _ a => (appPhase a).toNat)
  · intro Δ m v hv
    apply R.sumCases hv
    · intro Θ u a ha e
      simp only [e]
      apply (k 0).congr
      intro x
      simp [appPhase,Cal.phase]
    · intro Θ u g hg e
      simp only [e]
      apply (h.uR.up (m.comp u)).congr
      intro x
      simp [appPhase,Cal.phase,Map.comp]
  · intro Δ m i hi
    exact hi.add (k 1)
omit h in
lemma phase_nonneg {b : PrescribedCalendar} (a : App b) : 0 ≤ appPhase a.val := by
  obtain ⟨((j|i)|(x|y)),hf⟩ := a
  · rcases j with (((a|g)|r)|u)
    · simp [appPhase,Cal.phase]
    · simp [appPhase,Cal.phase]
    · cases r <;> cases hf
    · cases hf
  · simp [appPhase]
  · cases hf
  · cases hf
lemma dueR (hj : KeyR Γ j) (ht : R Γ t) :
    Tst Γ (fun x => (guide (c x)).Due (t x) (j x).val) := by
  have b := h.dailyB (j:=fun x => (j x).val) hj
  apply ((ht.mod b).eq ((h.phaseR hj).mod b)).congr
  intro x
  unfold Flat.Run.Due
  rw [(act_eq _).1]
  conv_rhs => rw [← Int.toNat_of_nonneg (phase_nonneg (j x)),Int.natCast_modEq_iff]
  rfl
lemma pieces : Dom Γ (fun x => Piece (c x)) := by
  apply h.apps.sigma
  intro Δ m a ha
  apply (h.codes.up m).sigma
  intro Θ u b hb
  apply (fin ((h.up (m.comp u)).strideR hb)).sub
  intro Λ w v hv
  have p := h.up ((m.comp u).comp w)
  have t : R Λ (fun x => (v x).val) := hv
  exact (key_eq (p.codeR (j:=fun x => a (u (w x))) (ha.up (u.comp w)) t)
    (b:=fun x => b (w x)) (hb.up w)).and
    (p.dueR (j:=fun x => a (u (w x))) (ha.up (u.comp w)) t)
lemma colR {v : ∀ x, Piece (c x)} (hv : KeyR Γ v) : KeyR Γ (fun x => col (v x)) := by
  apply (h.appColR (fstS hv) (t:=fun x => (v x).2.2.val.val) (sndS (sndS hv))).congr
  intro x
  dsimp only
  rw [col,(act_eq _).2]
  rfl
end Calendar
end Loop.U
#print axioms Loop.U.Calendar.pieces
