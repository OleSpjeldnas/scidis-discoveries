import UnaryPinwheelScheduling.UAxes
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}

open PolyBridge.Free
def single {Y : Type} (w : Y → Word) (v : Y → ℕ) : Ctx :=
  ⟨Y,Unit,w,fun y _ => v y,⟨.var (),fun _ _ => le_rfl⟩⟩
def drop {Y : Type} (w : Y → Word) (v : Y → ℕ) : Map (single w v) input :=
  ⟨w,fun _ => rfl,by
    rintro f ⟨t,ht⟩
    exact ⟨closed t, fun y => (closed_ok ..).trans (ht _)⟩⟩
lemma newR {Y : Type} (w : Y → Word) (v : Y → ℕ) : R (single w v) v :=
  ⟨.var (),fun _ => rfl⟩
theorem Calendar.jobCodes {C : Word → PrescribedCalendar} (h : Calendar input C) :
    Nonempty (JobCodes C) := by
  obtain ⟨b,⟨t,ht⟩,hb⟩ := h.allJobs.bound
  obtain ⟨w,hw⟩ := h.wR
  obtain ⟨q,hq⟩ := h.allJobs.valid (drop (Y:=Word × ℕ) Prod.fst Prod.snd) (newR _ _)
  let J := fun v => All (C v)
  let m := drop (Y:=Sigma J) Sigma.fst (fun y => indexKey y.2)
  have a : KeyR (single (Y:=Sigma J) Sigma.fst (fun y => indexKey y.2)) (fun y => y.2) :=
    newR _ _
  obtain ⟨p,hp⟩ := (h.up m).spanR a
  obtain ⟨s,hs⟩ := (h.up m).deltaR a
  refine ⟨⟨t,q,w,p,s,fun v => ⟨fun j => ?_,fun i _ => hq (v,i)⟩,hw,
    fun v j => hp ⟨v,j⟩,fun v j => hs ⟨v,j⟩⟩⟩
  exact (hb v j).trans_eq (ht v).symm
end Loop.U
#print axioms Loop.U.Calendar.jobCodes
