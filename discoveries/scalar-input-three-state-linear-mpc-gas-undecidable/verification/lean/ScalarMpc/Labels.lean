import ScalarMpc.Control
namespace ScalarMpc.Register.Source.Cmd
noncomputable section

/-- Finite label space, closed even for arbitrary counter contents. -/
def Closed (c : Cmd) (L : List (List Cmd)) := ∀ x : Reg, x.pc ∈ L → (step c x).pc ∈ L

lemma local_labels (c p : Cmd) (l : List Cmd) :
    ∃ L : List (List Cmd), (p::l) ∈ L ∧
      ∀ x : Reg, x.pc ∈ L → (step c x).pc = l ∨ (step c x).pc ∈ L := by
  induction p generalizing l with
  | nop | inc | tick | mark =>
    refine ⟨[_], List.mem_singleton_self _,?_⟩
    rintro ⟨v,s,a,r⟩ h
    simp only [List.mem_singleton] at h
    subst v
    exact Or.inl rfl
  | seq p q hp hq =>
    obtain ⟨P,hP,hP'⟩ := hp (q::l)
    obtain ⟨Q,hQ,hQ'⟩ := hq l
    refine ⟨(seq p q::l)::(P++Q),List.mem_cons_self,fun x h => ?_⟩
    simp only [List.mem_cons,List.mem_append] at h ⊢
    rcases h with he | h | h
    · obtain ⟨v,s,a,r⟩ := x
      change v = _ at he
      subst v
      exact .inr (.inr (.inl hP))
    · rcases hP' x h with e|h'
      · exact .inr (.inr (.inr (e.symm ▸ hQ)))
      · exact .inr (.inr (.inl h'))
    · rcases hQ' x h with e|h'
      · exact .inl e
      · exact .inr (.inr (.inr h'))
  | consume i p ih =>
    obtain ⟨P,hP,hP'⟩ := ih (consume i p::l)
    refine ⟨(consume i p::l)::P,List.mem_cons_self,fun x h => ?_⟩
    simp only [List.mem_cons] at h ⊢
    rcases h with he|h
    · obtain ⟨v,s,a,r⟩ := x
      change v = _ at he
      subst v
      simp only [step]
      split
      · exact .inl rfl
      · exact .inr (.inr hP)
    · exact .inr (hP' x h)
  | spend i p ih =>
    obtain ⟨P,hP,hP'⟩ := ih (spend i p::l)
    refine ⟨(spend i p::l)::P,List.mem_cons_self,fun x h => ?_⟩
    simp only [List.mem_cons] at h ⊢
    rcases h with he|h
    · obtain ⟨v,s,a,r⟩ := x
      change v = _ at he
      subst v
      simp only [step]
      split
      · exact .inl rfl
      · exact .inr (.inr hP)
    · exact .inr (hP' x h)
  | drain p ih =>
    obtain ⟨P,hP,hP'⟩ := ih (drain p::l)
    refine ⟨(drain p::l)::P,List.mem_cons_self,fun x h => ?_⟩
    simp only [List.mem_cons] at h ⊢
    rcases h with he|h
    · obtain ⟨v,s,a,r⟩ := x
      change v = _ at he
      subst v
      simp only [step]
      split
      · exact .inl rfl
      · exact .inr (.inr hP)
    · exact .inr (hP' x h)

theorem finite_control (c : Cmd) : ∃ L : List (List Cmd), [] ∈ L ∧ [c] ∈ L ∧ Closed c L := by
  obtain ⟨P,hP,hP'⟩ := local_labels c c []
  refine ⟨[]::P,List.mem_cons_self,List.mem_cons_of_mem _ hP,fun x h => ?_⟩
  simp only [List.mem_cons] at h ⊢
  rcases h with he|h
  · obtain ⟨v,s,a,r⟩ := x
    change v = _ at he
    subst v
    exact .inr hP
  · exact hP' x h

end
end ScalarMpc.Register.Source.Cmd
