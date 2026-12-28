import UnaryPinwheelScheduling.PolyUniversal
noncomputable section
namespace PolyBridge.Free
open UnaryPinwheel Win
open scoped Classical
set_option maxHeartbeats 1200000

/-- A necessary condition for PW of the emitted word. All phase and position
    data here come from one schedule. Positions of fillers need not match f. -/
structure Recovery (c : PrescribedCalendar) where
  S : Solid c
  f : Name c ≃ Name c
  mixed : S.owns f
  anchors : ∀ x (z : Z c x) (i : Fin (axis z-1)), S.column ⟨x,z,.inl i⟩ = f x
  blockers : ∀ x (z : Z c x) (j : BAt x), S.column ⟨x,z,.inr (.inl j)⟩ = f x
  capacity : ∀ t : ℤ,
    Fintype.card {j // S.apps t j} ≤ Fintype.card {x // ¬ S.denied f t x}

theorem necessary {c : PrescribedCalendar} (h : PW (word c)) : Nonempty (Recovery c) := by
  obtain ⟨S⟩ := solid h
  obtain ⟨f,hf,ha,hb⟩ := S.restored
  exact ⟨⟨S,f,hf,ha,hb,S.capacity f⟩⟩

theorem calendar_emit (c : PrescribedCalendar)
    (h : ∃ P, 1 ≤ P ∧ Nonempty (PeriodicCalendarSchedule c P)) : PW (word c) := by
  obtain ⟨_,_,⟨S⟩⟩ := h
  exact (ordinaryDaily_iff_PW_dailyToPinwheelWord _).1
    ⟨run (expand (Board.toFlat (Cal.construct S))) (same_ph S)⟩

theorem order_emit {c : PrescribedCalendar} (h : Feasible c) : PW (word c) :=
  calendar_emit _ ((Cal.calendar_iff_named _).2 ((named_iff _).2 h))
end PolyBridge.Free
#print axioms PolyBridge.Free.necessary
#print axioms PolyBridge.Free.calendar_emit
#print axioms PolyBridge.Free.order_emit
