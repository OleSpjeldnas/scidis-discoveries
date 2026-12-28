import ScalarMpc.ClockBridge
/-! One fixed primitive-recursive two-input success test. We use the
undecidability of termination on fixed input zero. -/
namespace ScalarMpc.Register.Source
open Nat.Partrec.Code Denumerable
noncomputable section

def E (e t : ℕ) : Bool := (evaln t (ofNat Nat.Partrec.Code e) 0).isSome
def Reports (e : ℕ) := ∃ t, E e t = true

theorem prim : Primrec₂ E :=
  Primrec.option_isSome.comp (primrec_evaln.comp
    ((Primrec.snd.pair ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst)).pair
      (Primrec.const 0)))

theorem exact_code (c : Nat.Partrec.Code) :
    Reports (Encodable.encode c) ↔ (c.eval 0).Dom := by
  simp only [Reports,E,ofNat_encode,Option.isSome_iff_exists,Part.dom_iff_mem,evaln_complete]
  exact exists_comm

theorem undecidable : ¬ ComputablePred Reports := by
  rintro ⟨d,h⟩
  apply ComputablePred.halting_problem 0
  have ht : ComputablePred (fun c : Nat.Partrec.Code => Reports (Encodable.encode c)) :=
    ⟨fun c => d _,h.comp Primrec.encode.to_comp⟩
  exact ht.of_eq exact_code

theorem diagonal {f : ℕ →. Bool} (hf : Partrec f) {g : ℕ → ℕ} (hg : Computable g)
    (h : ∀ e, ∃ b, b ∈ f (g e) ∧ (b = true ↔ Reports e)) : False := by
  classical
  apply undecidable
  refine ⟨Classical.decPred _,?_⟩
  change Partrec (fun e => Part.some (decide (Reports e)))
  apply (hf.comp hg).of_eq
  intro e
  obtain ⟨b,hb,he⟩ := h e
  refine (Part.eq_some_iff.mpr hb).trans ?_
  congr 1
  cases b <;> simp_all

end
end ScalarMpc.Register.Source
