import UnaryPinwheelScheduling.UFinish
open UnaryPinwheel Machine
open scoped Classical
namespace Loop

theorem jobTime : JobTime := by
  intro Q A G _ _ _ _ _ _ _ _ _ _ M c d
  obtain ⟨r⟩ := codeTime M c d
  exact ⟨r.daily⟩

theorem compilerTime : CompilerTime := by
  intro Q A G _ _ _ _ _ _ _ _ _ _ M c d
  exact compile_daily M c d (jobTime M c d)

/-- A single pair of terms for the source language. Both the work and the
    full unary output have polynomial bounds on every input, including no instances. -/
theorem explicit_reduction (L : Word → Prop) (hL : Machine.PSPACE L) :
    ∃ (T : Transducer) (d e : ℕ), ∀ v,
      T.work v ≤ (v.length + 2)^d ∧ (T.output v).length ≤ (v.length + 2)^e ∧
      Explicit (T.output v) ∧ (L v ↔ PW (T.output v)) := by
  obtain ⟨Q,A,G,iQ,iA,iG,M,c,d,hd⟩ := hL
  let : Canon.Indexer Q := ⟨fun x => (Fintype.equivFin Q x).val,Fin.val_injective.comp (Fintype.equivFin Q).injective⟩
  let : Canon.Indexer A := ⟨fun x => (Fintype.equivFin A x).val,Fin.val_injective.comp (Fintype.equivFin A).injective⟩
  let : Canon.Indexer G := ⟨fun x => (Fintype.equivFin G x).val,Fin.val_injective.comp (Fintype.equivFin G).injective⟩
  let : Nonempty Q := ⟨M.init⟩
  obtain ⟨T,ht⟩ := compilerTime M c d
  obtain ⟨e,he⟩ := compiler_spec M hd
  obtain ⟨r,hr⟩ := T.small
  refine ⟨T,r,e,fun v => ⟨hr v,?_⟩⟩
  rw [ht]
  exact ⟨(he v).2.2.1,(he v).2.1,(he v).1⟩

/-- The target expanded to explicit positive entries and two-sided integer time. -/
theorem explicit_unary_pinwheel :
    Machine.PSPACE PW ∧ ∀ L, Machine.PSPACE L →
      ∃ (T : Transducer) (d e : ℕ), ∀ v,
        T.work v ≤ (v.length + 2)^d ∧ (T.output v).length ≤ (v.length + 2)^e ∧
        ∃ a : List ℕ, decodeUnary (T.output v) = some a ∧ a ≠ [] ∧
          (∀ i ∈ a, 0 < i) ∧ encodeUnary a = T.output v ∧
          (L v ↔ ∃ S : ℤ → Fin a.length, ∀ (i : Fin a.length) (t : ℤ),
            ∃ u : ℤ, t ≤ u ∧ u < t + a.get i ∧ S u = i) := by
  refine ⟨Machine.membership,fun L hL => ?_⟩
  obtain ⟨T,d,e,h⟩ := explicit_reduction L hL
  refine ⟨T,d,e,fun v => ?_⟩
  obtain ⟨hw,hl,⟨a,hd,hn,hp,he⟩,hiff⟩ := h v
  refine ⟨hw,hl,a,hd,hn,hp,he,hiff.trans ?_⟩
  simp only [PW,hd,Option.some.injEq]
  exact ⟨by rintro ⟨_,rfl,S,hS⟩; exact ⟨S,hS⟩,fun ⟨S,hS⟩ => ⟨a,rfl,S,hS⟩⟩
end Loop
#print axioms Loop.jobTime
#print axioms Loop.compilerTime
#print axioms Loop.explicit_reduction
#print axioms Loop.explicit_unary_pinwheel
