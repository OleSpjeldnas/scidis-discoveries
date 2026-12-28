import UnaryPinwheelScheduling.Pipeline
import UnaryPinwheelScheduling.Domains
open UnaryPinwheel
namespace Machine
variable {Q A G : Type} [Fintype Q] [Fintype A] [Fintype G]
  [DecidableEq Q] [DecidableEq A] [DecidableEq G] [Canon.Indexer Q] [Canon.Indexer A] [Canon.Indexer G]
  [Nonempty Q] (M : Program Q A G)

/-- This declaration is compiled. Only the alphabets, finite transition table and
    polynomial are fixed parameters. The input word is the sole varying argument. -/
def compiler (c d : ℕ) (v : Word) : Word := transform M c d v

theorem compiler_spec {L : Word → Prop} {c d : ℕ} (h : Decides M L c d) :
    ∃ e : ℕ, ∀ v, (L v ↔ PW (compiler M c d v)) ∧ Explicit (compiler M c d v) ∧
      (compiler M c d v).length ≤ (v.length+2)^e ∧
      PolyBridge.scans (calendarOfCNF (source M c d v)) ≤ (v.length+2)^e := by
  have wc := transform_small M c d
  have a : PolyBridge.Small List.length (fun v => PolyBridge.size (calendarOfCNF (source M c d v))) :=
    ((PolyBridge.Small.const 600).mul ((source_bound M c d).add (PolyBridge.Small.const 1))).mono
      (fun v => PolyBridge.calendar_linear _)
  obtain ⟨e,he⟩ := wc.add (a.chain (PolyBridge.scans_small.compose
    (fun v => calendarOfCNF (source M c d v))))
  exact ⟨e,fun v => ⟨transform_correct M v h,transform_explicit M v c d,
    (Nat.le_add_right ..).trans (he v),(Nat.le_add_left ..).trans (he v)⟩⟩
end Machine
#print axioms Machine.compiler_spec
