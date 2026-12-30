import Price
open Lean.Grind Std
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Window
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]

/- Fractional relaxation with per-bin large-item count constraint. Here the per-bin
   count only covers sizes strictly above four fifths of capacity. -/
variable {cs js : List K} {d x : K}
/- An LP row is one machine. Record positive assignments by (job size,
   fraction), allowing repeated sizes and omitting zero assignments. -/
structure Row (K : Type) where
  cap : K
  shares : List (K × K)

def Row.charge (b : Row K) (f : K → K) := tot (fun t => t.2 * f t.1) b.shares
def big (s x : K) : K := if 4*s < 5*x then 1 else 0

structure Row.Valid (b : Row K) : Prop where
  support : ∀ t ∈ b.shares, 0 ≤ t.2 ∧ 0 ≤ t.1 ∧ t.1 ≤ b.cap
  work : b.charge id ≤ b.cap
  count : b.charge (big b.cap) ≤ 1

/- Conservation on the size histogram. Testing with indicator functions
   gives equality of mass at each job size, including its multiplicity. -/
def Fractional (cs js : List K) : Prop :=
  ∃ rows : List (Row K), (rows.map Row.cap).Perm cs ∧
    (∀ b ∈ rows, b.Valid) ∧ (∀ f : K → K, tot (fun b => b.charge f) rows = tot f js)

theorem live_big (ok : 0 ≤ d) {s : K} (discount : w d s ≠ s)
    (le : x ≤ s) (alive : d < x) : 4*s < 5*x := by
  unfold w at discount; grind

theorem Row.bound {b : Row K} (valid : b.Valid) (ok : 0 ≤ d) : b.charge (w d) ≤ (w d) b.cap := by
  by_cases full : (w d) b.cap = b.cap
  · rw [full]
    suffices le : b.charge (w d) ≤ b.charge id by have := valid.work; grind
    apply tot_le
    intro t mt
    have sup := valid.support t mt
    have le := ceiling sup.2.1 d
    simp only [id]
    exact OrderedRing.mul_le_mul_of_nonneg_left le sup.1
  · have row : b.charge (w d) ≤ b.charge (big b.cap) * (w d) b.cap := by
      have fact : ∀ l : List (K × K),
          (∀ t ∈ l, 0 ≤ t.2 ∧ 0 ≤ t.1 ∧ t.1 ≤ b.cap) →
          tot (fun t => t.2 * (w d) t.1) l ≤ tot (fun t => t.2 * big b.cap t.1) l * (w d) b.cap := by
        intro l
        induction l with
        | nil => simp only [tot]; grind
        | cons t l ih =>
          intro all
          obtain ⟨⟨pos,nn,le⟩,rest⟩ := List.forall_mem_cons.mp all
          have rec' := ih rest
          have limit : (w d) t.1 ≤ big b.cap t.1 * (w d) b.cap := by
            by_cases alive : d < t.1
            · have large := live_big ok full le alive
              have := mono ok le
              simp only [big,ite_eq_left large]; grind
            · have := nonneg ok b.cap
              rw [free (show t.1 ≤ d by grind)]
              unfold big; split <;> grind
          have prod := OrderedRing.mul_le_mul_of_nonneg_left limit pos
          simp only [tot]
          grind
      exact fact b.shares valid.support
    have cnt := OrderedRing.mul_le_mul_of_nonneg_right valid.count (nonneg ok b.cap)
    grind

theorem Fractional.prices (h : Fractional cs js) : Dominates cs js := by
  obtain ⟨rows,eq,good,measure⟩ := h
  intro d ok _
  rw [← measure,← tot_perm (w d) eq,tot_map]
  exact tot_le (fun b mb => Row.bound (good b mb) ok)

end Window
