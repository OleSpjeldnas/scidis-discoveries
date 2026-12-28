import ScalarMpc.Enumerator
import ScalarMpc.FiniteProgram
namespace ScalarMpc.Register.Source
noncomputable section

theorem counter_enumerator : ∃ c : Cmd, c.FiniteProgram ∧
    ∀ e, c.Emits (e+1) ↔ Reports e := by
  obtain ⟨p,_,hp⟩ := enumerator
  refine ⟨Cmd.lower 0 p,Cmd.finite _,fun e => ?_⟩
  have h (k) : stages p (k+1) = p.exec (stages p k) := Function.iterate_succ_apply' _ _ _
  exact (Cmd.emit_iff h rfl _).trans (hp e)

theorem hard_program : ∃ c : Cmd, c.FiniteProgram ∧
    ¬ ComputablePred (fun e => c.Emits (e+1)) := by
  obtain ⟨c,hc,he⟩ := counter_enumerator
  exact ⟨c,hc,fun h => undecidable (h.of_eq he)⟩

end
end ScalarMpc.Register.Source
