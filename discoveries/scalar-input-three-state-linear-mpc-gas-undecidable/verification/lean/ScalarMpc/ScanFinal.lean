import ScalarMpc.ScanProgram
import ScalarMpc.ScanProper
import ScalarMpc.ScanRadius

namespace ScalarMpc.Register
open Classical
noncomputable section
namespace Scan
abbrev Alphabet (Q : Type) (N : ℕ) := Option (Site Q N)

variable (Q : Type) [Fintype Q] (N : ℕ)

def perm : Equiv.Perm (Alphabet Q N) :=
  Equiv.swap none ((Fintype.equivFin (Alphabet Q N)).symm ⟨0,Fintype.card_pos⟩)

def tape : Tape Q (Alphabet Q N) N where
  b := perm Q N none
  mark p := perm Q N (some p)
  read x := ((perm Q N).symm x).getD (C 0)
  ne p h := by have := (perm Q N).injective h; contradiction
  valid := by intro p; simp

lemma least : label (tape Q N).b = 0 := by simp [tape,perm,label]

namespace Layout.FiniteCode
variable {c : Source.Cmd} (E : FiniteCode c)

def scanner := (tape E.Label (width E.B)).radius E.program (least _ _)

/-- One fixed finite rule works for every parameter, including zero.
Immortality quantifies over all states and both unrestricted streams. -/
theorem scan_exact (n : ℕ) : ¬ Orbit (E.scanner.Action n) ↔ c.Emits n := by
  unfold scanner
  rw [Tape.exact_radius,E.counters.trace.exact_orbit,E.miss,not_not]

theorem table_exact (n : ℕ) : ¬ Orbit (E.scanner.machine.Step n) ↔ c.Emits n := by
  rw [Radius.exact_step,E.scan_exact]

end Layout.FiniteCode

theorem source_scanner :
    ∃ (c : Source.Cmd) (E : Layout.FiniteCode c),
      (∀ n, ¬ Orbit (E.scanner.Action n) ↔ c.Emits n) ∧
      (∀ e, c.Emits (e+1) ↔ Source.Reports e) := by
  obtain ⟨c,⟨L,B,h,h',hc,hb⟩,he⟩ := Source.counter_enumerator
  let E : Layout.FiniteCode c := ⟨L,B,h,h',hc,hb⟩
  exact ⟨c,E,E.scan_exact,he⟩

end Scan

/-- Fixed row count, fixed scalar actuation, fixed right-hand sides.
The input code is primitive recursive in the index of a program run at zero. -/
theorem scalar_mpc_reduction :
    ∃ (g : ℕ → ℕ) (m : ℕ), Primrec g ∧ ∀ e,
      ∃ (D : MPCInstance) (T : Vec3 → Vec3), Presents (g e) D ∧ D.m = m ∧
        D.Realizes T ∧ (∀ i, D.h i = 0) ∧ (∀ i, D.d i = -1) ∧ D.b = ![0,0,1] ∧
        (IsGAS T ↔ Source.Reports e) := by
  obtain ⟨c,E,hs,he⟩ := Scan.source_scanner
  obtain ⟨g,m,hg,h⟩ := E.scanner.reduction
  refine ⟨fun e => g (e+1),m,hg.comp Primrec.succ,fun e => ?_⟩
  obtain ⟨D,T,hp,hm,hr,hh,hd,hb,hg'⟩ := h (e+1)
  exact ⟨D,T,hp,hm,hr,hh,hd,hb,hg'.trans ((hs _).trans (he e))⟩

/-- No partial recursive decision procedure is correct on all promised data. -/
theorem scalar_mpc_undecidable : ¬ ∃ f, Solver f := by
  obtain ⟨c,E,_,he⟩ := Scan.source_scanner
  exact E.scanner.machine.no_solver_of_table (fun e => (E.table_exact _).trans (he e))

end
end ScalarMpc.Register
#print axioms ScalarMpc.Register.Scan.source_scanner
#print axioms ScalarMpc.Register.scalar_mpc_reduction
#print axioms ScalarMpc.Register.scalar_mpc_undecidable
