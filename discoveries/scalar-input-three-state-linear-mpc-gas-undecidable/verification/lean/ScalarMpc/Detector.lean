import ScalarMpc.FixedProgram
import ScalarMpc.Growth
import ScalarMpc.Reduction

namespace ScalarMpc.Register.Source
open Stack
noncomputable section
variable {A : Type} [Fintype A]

/-- The first working gap starts just after the base marker. The rest
of the frame after the next marker is immaterial for the observation. -/
def gap (b m : A) (tail : Stream' A) : ℕ → Stream' A
  | 0 => put m tail
  | n+1 => put b (gap b m tail n)

lemma gap_report {b m : A} (hm : m ≠ b) (tail : Stream' A) (n d : ℕ) :
    report b n (gap b m tail d) ↔ d = n := by
  induction n generalizing d with
  | zero =>
    cases d <;> simp [report,gap,put,hm]
  | succ n ih =>
    cases d with
    | zero => simp [report,gap,put,hm]
    | succ d =>
      change (b = b ∧ report b n (gap b m tail d)) ↔ d+1 = n+1
      simp [ih]

def Observe (c : Cmd) (b m : A) (tail : ℕ → Stream' A) (n : ℕ) :=
  ∃ t, (c.atTime t).pc = [] ∧ hit b n (enc (gap b m (tail t) ((c.atTime t).main 1)))

theorem observe_iff (c : Cmd) {b m : A} (hb : label b = 0) (hm : m ≠ b)
    (tail : ℕ → Stream' A) (n : ℕ) : Observe c b m tail n ↔ c.Emits n := by
  simp only [Observe,report_exact hb,gap_report hm,Cmd.Emits,Cmd.ReportsAt,Cmd.atTime]

theorem exact_detector :
    ∃ c : Cmd, c.FiniteProgram ∧ (∀ N t, Cmd.mass N (c.atTime t) ≤ t) ∧
      ∀ {A : Type} [Fintype A] {b m : A}, label b = 0 → m ≠ b →
        ∀ (tail : ℕ → Stream' A) e, Observe c b m tail (e+1) ↔ Reports e := by
  obtain ⟨c,hc,he⟩ := counter_enumerator
  refine ⟨c,hc,fun N t => Cmd.spare N c t,?_⟩
  intro A _ b m hb hm tail e
  exact (observe_iff c hb hm tail _).trans (he e)

end
end ScalarMpc.Register.Source
#print axioms ScalarMpc.Register.Source.exact_detector
