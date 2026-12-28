import UnaryPinwheelScheduling.UPiece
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

lemma xR : R Γ (fun x => X (c x)) := h.capR.prime (k 0)
lemma yR : R Γ (fun x => Y (c x)) := h.capR.prime (k 1)
lemma xyR : R Γ (fun x => XY (c x)) := h.xR.mul h.yR
variable {a : ∀ x, Name (c x)} {z : ∀ x, Z (c x) (a x)}
lemma pR (ha : KeyR Γ a) : R Γ (fun x => P (c x) (a x)) := h.capR.prime (ha.add (k 2))
lemma axisR (hz : KeyR Γ z) : R Γ (fun x => axis (z x)) :=
  (hz.eq (k 0)).ite h.xR h.yR
lemma otherR (hz : KeyR Γ z) : R Γ (fun x => other (z x)) :=
  (hz.eq (k 0)).ite h.yR h.xR
lemma bat (ha : KeyR Γ a) : Dom Γ (fun x => BAt (a x)) := by
  apply h.blocks.sub
  intro Δ m v hv
  exact key_eq ((h.up m).nameR hv) (b:=fun x => a (m x)) (ha.up m)
lemma fat (ha : KeyR Γ a) : Dom Γ (fun x => FAt (a x)) := by
  apply h.pieces.sub
  intro Δ m v hv
  exact key_eq ((h.up m).colR hv) (b:=fun x => a (m x)) (ha.up m)
lemma lines (ha : KeyR Γ a) (hz : KeyR Γ z) : Dom Γ (fun x => Line (z x)) :=
  (fin ((h.axisR hz).sub (k 1))).sum
    ((h.bat ha).sum ((fin ((h.otherR hz).sub (k 1))).prod (h.fat ha)))
lemma hard : Dom Γ (fun x => Hard (c x)) := by
  apply h.names.sigma
  intro Δ m v hv
  apply (fin ((h.up m).pR hv)).sigma
  intro Θ u w hw
  exact (h.up (m.comp u)).lines (a:=fun x => v (u x)) (hv.up u) hw
lemma allJobs : Dom Γ (fun x => All (c x)) := h.apps.sum h.hard
lemma periodR {v : ∀ x, Piece (c x)} (hv : KeyR Γ v) : R Γ (fun x => period (v x)) :=
  h.strideR (fstS (sndS hv))
lemma lenR (ha : KeyR Γ a) (hz : KeyR Γ z) {l : ∀ x, Line (z x)}
    (hl : KeyR Γ l) : R Γ (fun x => Free.len (z:=z x) (l x)) := by
  have t := (h.pR ha).mul (h.axisR hz)
  apply R.sumCases hl
  · intro Δ m v hv e
    simp only [e]
    exact t.up m
  · intro Δ m v hv e
    simp only [e]
    apply R.sumCases hv
    · intro Θ u j hj ej
      simp only [ej]
      exact (t.up (m.comp u)).mul ((h.up (m.comp u)).dailyB (j:=fun x => (j x).val.val) hj)
    · intro Θ u f hf ef
      simp only [ef]
      have s : KeyR Θ (fun x => (f x).2.val) := sndK hf
      exact (((h.pR ha).mul h.xyR).up (m.comp u)).mul
        ((h.up (m.comp u)).periodR s)
lemma spanR {v : ∀ x, All (c x)} (hv : KeyR Γ v) : R Γ (fun x => span (v x)) := by
  apply R.sumCases hv
  · intro Δ m j hj e
    simp only [e]
    exact (h.xyR.up m).mul ((h.up m).dailyB (j:=fun x => (j x).val) hj)
  · intro Δ m w hw e
    simp only [e]
    exact (h.up m).lenR (fstS hw) (fstS (sndS hw)) (sndS (sndS hw))
lemma deltaR {v : ∀ x, All (c x)} (hv : KeyR Γ v) : R Γ (fun x => delta (v x)) := by
  apply R.sumCases hv
  · intro Δ m j hj e
    simp only [e]
    exact (h.up m).dailyD (j:=fun x => (j x).val) hj
  · intro Δ m w hw e
    simp only [e]
    exact k 0
end Calendar
end Loop.U
#print axioms Loop.U.Calendar.spanR
