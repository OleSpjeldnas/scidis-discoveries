import UnaryPinwheelScheduling.PolyDensity
noncomputable section
open UnaryPinwheel
namespace PolyBridge.Free
open Win Cal
open scoped Classical
set_option maxHeartbeats 800000
variable {c : PrescribedCalendar}
def run (R : (daily c).Run Fin.val) (hr : Matches R) : OrdinaryDailySchedule (ordinary c) where
  phase i := ph (enum c i) % (span (enum c i):ℤ)
  hphase_lo i := Int.emod_nonneg _ (by have := span_pos (enum c i);omega)
  hphase_hi i := Int.emod_lt_of_pos _ (by have := span_pos (enum c i);omega)
  hour i := put R (enum c i)
  hdistinct := by
    intro t i j h g e
    exact (enum c).injective (put_inj R hr t ((live_iff t (enum c i)).1 h)
      ((live_iff t (enum c j)).1 g) e)
  hascent := by
    intro i t h
    have hg := (live_iff t (enum c i)).1 h
    change (put R (enum c i) (t + span (enum c i))).val ≤
        (put R (enum c i) t).val + delta (enum c i)
    generalize enum c i = j at hg ⊢
    rcases j with j|j
    · obtain ⟨d,rfl⟩ := hg.1
      change (R.atC j.val (logical c (XY c*d + ((XY c*(daily c).b j.val:ℕ):ℤ)))).val ≤
        (R.atC j.val (logical c (XY c*d))).val + (daily c).d j.val
      have hd := (hr j.val _).2 hg.2
      rw [Nat.cast_mul,←mul_add,logical_mul,logical_mul]
      rw [logical_mul] at hd;exact R.asc _ _ hd
    · exact le_rfl

def word (c : PrescribedCalendar) := dailyToPinwheelWord (ordinary c)
theorem emit {r s : ℕ} (R : CNFRelation r s) (h : HasBoolCycle R) :
    PW (word (calendarOfCNF R)) := by
  obtain ⟨P,_,⟨S⟩⟩ := (hasBoolCycle_iff_calendar_feasible R).1 h
  exact (ordinaryDaily_iff_PW_dailyToPinwheelWord _).1
    ⟨run (expand (Board.toFlat (construct S))) (same_ph S)⟩
end PolyBridge.Free
#print axioms PolyBridge.Free.emit
