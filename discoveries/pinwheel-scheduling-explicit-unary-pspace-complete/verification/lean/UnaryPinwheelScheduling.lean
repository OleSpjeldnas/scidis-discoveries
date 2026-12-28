import UnaryPinwheelScheduling.UExplicit

namespace UnaryPinwheelScheduling

theorem explicitUnaryPinwheel :
    Machine.PSPACE UnaryPinwheel.PW ∧ ∀ L, Machine.PSPACE L →
      ∃ (T : Loop.Transducer) (d e : ℕ), ∀ v,
        T.work v ≤ (v.length + 2)^d ∧ (T.output v).length ≤ (v.length + 2)^e ∧
        ∃ a : List ℕ, UnaryPinwheel.decodeUnary (T.output v) = some a ∧ a ≠ [] ∧
          (∀ i ∈ a, 0 < i) ∧ UnaryPinwheel.encodeUnary a = T.output v ∧
          (L v ↔ ∃ S : ℤ → Fin a.length, ∀ (i : Fin a.length) (t : ℤ),
            ∃ u : ℤ, t ≤ u ∧ u < t + a.get i ∧ S u = i) :=
  Loop.explicit_unary_pinwheel

end UnaryPinwheelScheduling
