import ScalarMpc.Labels
import ScalarMpc.Emits
namespace ScalarMpc.Register.Source.Cmd
noncomputable section

/-- The largest data or auxiliary address inspected or written by this
instruction, with zero also used for the separate scratch counter.
The report instruction reads data register one. -/
def address : List Cmd → ℕ
  | [] => 1
  | inc i :: _ | tick i :: _ | consume i _ :: _ | spend i _ :: _ => i
  | _ => 0

def FiniteProgram (c : Cmd) := ∃ (L : List (List Cmd)) (B : ℕ),
  [] ∈ L ∧ [c] ∈ L ∧ Closed c L ∧ ∀ l ∈ L, address l < B

lemma finite (c : Cmd) : FiniteProgram c := by
  obtain ⟨L,h,h',hc⟩ := finite_control c
  have bound (K : List (List Cmd)) : ∃ B, ∀ l ∈ K, address l < B := by
    induction K with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨B,hB⟩ := ih
      refine ⟨B + address a + 1,fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl|h
      · omega
      · have := hB _ h
        omega
  obtain ⟨B,hB⟩ := bound L
  exact ⟨L,B,h,h',hc,hB⟩

end
end ScalarMpc.Register.Source.Cmd
