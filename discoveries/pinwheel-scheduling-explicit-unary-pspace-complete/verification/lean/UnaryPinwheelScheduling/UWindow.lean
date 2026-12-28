import UnaryPinwheelScheduling.UOld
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

lemma uR : R Γ (fun x => U (c x)) := h.count.add (k 2)
lemma wR : R Γ (fun x => W (c x)) := ((k 2).mul h.count).add (k 1)
lemma kWin : R Γ (fun x => K (c x)) := h.count.add (k 1)
lemma names : Dom Γ (fun x => Name (c x)) := fin h.wR
lemma indices : Dom Γ (fun x => Index (c x)) := fin h.kWin
lemma oldR {v : ∀ x, C (c x)} (hv : KeyR Γ v) : KeyR Γ (fun x => Win.old (c x) (v x)) :=
  (h.locR hv).add (k 1)
lemma usedR {v : ∀ x, Used (c x)} (hv : KeyR Γ v) :
    KeyR Γ (fun x => useAt (c x) (v x)) := by
  apply R.sumCases hv
  · intro Δ m a ha e
    simp only [e]
    exact ((h.up m).oldR ha).pair (k 0)
  · intro Δ m a ha e
    simp only [e]
    exact ((fstK ha).add (sndK ha)).pair ((fstK ha).add (k 1))
lemma gaps : Dom Γ (fun x => Gap (c x)) := by
  apply (h.names.prod (fin h.uR)).sub
  intro Δ m v hv
  apply ((h.cols.sum (h.indices.prod h.indices)).up m).all
  intro Θ u a ha
  exact (key_eq (hv.up u) ((h.up (m.comp u)).usedR ha)).not
lemma tR : R Γ (fun x => T (c x)) := by
  have hb := h.oldJobs.maximum (F:=fun x => (oldF (c x)).b) (fun m _ e => (h.up m).oldPeriod e)
  exact (h.uR.add hb).prime (k 0)
lemma links : Dom Γ (fun x => Links (c x)) := h.indices.prod (fin h.tR)
lemma qwR {l : ∀ x, Links (c x)} (hl : KeyR Γ l) :
    R Γ (fun x => qW (c x) (l x)) := h.tR.prime (h.links.rank hl)
lemma guards : Dom Γ (fun x => Σ l, WB (c x) l) := by
  apply h.links.sigma
  intro Δ m l hl
  exact blockers (l:=fun x => link (c (m x)) (l x)) (h.kWin.up m) ((h.up m).qwR hl) (k 0)
lemma dailyJobs : Dom Γ (fun x => Job (c x)) :=
  (h.oldJobs.sum h.indices).sum (h.gaps.sum h.guards)
lemma dailyB {j : ∀ x, Job (c x)} (hj : KeyR Γ j) :
    R Γ (fun x => (daily (c x)).b (j x)) := by
  apply R.sumCases hj
  · intro Δ m v hv e
    simp only [e]
    apply R.sumCases hv
    · intro Θ u a ha ea
      simp only [ea]
      exact (h.uR.up (m.comp u)).mul ((h.up (m.comp u)).oldPeriod ha)
    · intro Θ u a ha ea
      simp only [ea]
      exact h.uR.up (m.comp u)
  · intro Δ m v hv e
    simp only [e]
    apply R.sumCases hv
    · intro Θ u a ha ea
      simp only [ea]
      exact h.uR.up (m.comp u)
    · intro Θ u a ha ea
      simp only [ea]
      exact ((h.uR.mul h.tR).up (m.comp u)).mul ((h.up (m.comp u)).qwR (fstS ha))
lemma dailyD {j : ∀ x, Job (c x)} (hj : KeyR Γ j) :
    R Γ (fun x => (daily (c x)).d (j x)) := by
  apply R.sumCases hj
  · intro Δ m v hv e
    simp only [e]
    apply R.sumCases hv
    · intro Θ u a ha ea
      simp only [ea]
      exact (h.up (m.comp u)).oldShift ha
    · intro Θ u a ha ea
      simp only [ea]
      exact h.count.up (m.comp u)
  · intro Δ m v hv e
    simp only [e]
    exact k 0
lemma dailyFixed {j : ∀ x, Job (c x)} (hj : KeyR Γ j) :
    KeyR Γ (fun x => (daily (c x)).fixed (j x)) := by
  apply R.sumCases hj
  · intro Δ m v hv e
    simp only [e]
    apply R.sumCases hv
    · intro Θ u a ha ea
      simp only [ea]
      change KeyR Θ (fun x => ((oldF (c (m (u x)))).fixed (a x)).map (Win.old _))
      apply R.optCases ((h.up (m.comp u)).oldFixed ha)
      · intro Λ w eb
        simp only [Map.comp] at eb; simp only [eb]
        exact k 0
      · intro Λ w b hb eb
        simp only [Map.comp] at eb; simp only [eb]
        exact ((h.up ((m.comp u).comp w)).oldR hb).add (k 1)
    · intro Θ u a ha ea
      simp only [ea]
      exact k 0
  · intro Δ m v hv e
    simp only [e]
    apply R.sumCases hv
    · intro Θ u a ha ea
      simp only [ea]
      have t : KeyR Θ (fun x => (a x).val) := ha
      exact (fstK t).add (k 1)
    · intro Θ u a ha ea
      simp only [ea]
      exact ((fstK (fstS ha)).add (fstS (sndS ha))).add (k 1)
lemma apps : Dom Γ (fun x => App (c x)) := by
  apply h.dailyJobs.sub
  intro Δ m v hv
  exact key_eq ((h.up m).dailyFixed hv) (b:=fun _ => none) (k 0)
lemma blocks : Dom Γ (fun x => Block (c x)) := by
  apply h.dailyJobs.sub
  intro Δ m v hv
  apply (key_eq ((h.up m).dailyFixed hv) (b:=fun _ => none) (k 0)).not.congr
  intro x
  exact Option.isSome_iff_ne_none.symm
lemma nameR {j : ∀ x, Block (c x)} (hj : KeyR Γ j) : KeyR Γ (fun x => name (j x)) := by
  have t : KeyR Γ (fun x => (j x).val) := hj
  exact ((h.dailyFixed t).sub (k 1)).congr (fun x => by dsimp only; rw [Free.fixed (j x)];rfl)
lemma codes : Dom Γ (fun x => Code (c x)) := (h.lset.sum h.links).opt
lemma strideR {a : ∀ x, Code (c x)} (ha : KeyR Γ a) :
    R Γ (fun x => stride (a x)) := by
  apply R.optCases ha
  · intro Δ m e
    simp only [e]
    exact (h.uR.mul ((k 2).mul h.height)).up m
  · intro Δ m v hv e
    simp only [e]
    apply R.sumCases hv
    · intro Θ u l hl el
      simp only [el]
      have g := h.up (m.comp u)
      exact g.uR.mul (((k 2).mul g.height).mul (g.qR hl))
    · intro Θ u l hl el
      simp only [el]
      have g := h.up (m.comp u)
      exact (g.uR.mul g.tR).mul (g.qwR hl)
lemma capR : R Γ (fun x => cap (c x)) :=
  (h.dailyJobs.maximum (F:=fun x => (daily (c x)).b) (fun m _ e => (h.up m).dailyB e)).add
    (h.codes.maximum (F:=fun _ => stride) (fun m _ e => (h.up m).strideR e))
end Calendar
end Loop.U
#print axioms Loop.U.Calendar.capR
#print axioms Loop.U.Calendar.blocks
