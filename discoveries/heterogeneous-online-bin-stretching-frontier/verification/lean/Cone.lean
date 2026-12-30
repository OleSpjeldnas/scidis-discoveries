import Safe
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Stretch
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
namespace Frontier
open Lower Lower.Lane

variable {d : Region K} {js : List K} {x y z p q t u v s h : K}

def observe (d : Region K) (f : Lane → K) (o : Trio) (phase : Phase) : List K → Lane
  | [] => .fast
  | p::js =>
    let m := route d f o phase p
    if js.isEmpty then m.target
    else observe d (debit f m.target p) m.order m.phase js

theorem within {o : Trio} {f : Lane → K} {phase : Phase} {A : List K → Lane}
    {history : List K} (fit : possible d js) (pos : ∀ p ∈ js, 0 < p)
    (ready : Ready d f o phase js)
    (agrees : ∀ p l, A (history ++ p::l) = observe d f o phase (p::l)) (i : Lane) :
    load A history js i ≤ f i := by
  induction js generalizing f o phase history with
  | nil =>
    have cover : i = o.i ∨ i = o.j ∨ i = o.k := by
      have dist := ready.1
      obtain ⟨a,b,c⟩ := o
      change a ≠ b ∧ a ≠ c ∧ b ≠ c at dist
      grind [cases Lane]
    have h := ready.2.2
    simp only [load,Good] at *; grind
  | cons p js ih =>
    let m := route d f o phase p
    have next : Ready d (debit f m.target p) m.order m.phase js := route_safe fit pos ready
    have action : A (history ++ [p]) = m.target := by
      rw [agrees]
      simp only [observe,List.isEmpty_nil,ite_true,m]
    have tail : ∀ r l, A ((history++[p]) ++ r::l) =
        observe d (debit f m.target p) m.order m.phase (r::l) := by
      intro r l
      rw [List.append_assoc,List.singleton_append,agrees]
      simp only [observe,List.isEmpty_cons,Bool.false_eq_true,ite_false,m]
    have w := ih (Feasible.tail fit) (List.forall_mem_cons.mp pos).2 next tail
    rw [load,action]
    unfold debit at w
    grind

def initial : Trio := ⟨.right,.left,.fast⟩
def beginCapacity (d : Region K) : Lane → K
  | .right => d.A
  | .left => d.B
  | .fast => d.C

def active (d : Region K) : List K → Lane :=
  observe d (beginCapacity d) initial (.initial .none)

theorem active_bound (d : Region K) (pos : ∀ p ∈ js, 0 < p)
    (fit : possible d js) (i : Lane) : load (active d) [] js i ≤ beginCapacity d i := by
  have ready : Ready d (beginCapacity d) initial (.initial .none) js := by
    have := d.basic; have := d.slack; have := fit.work
    simp only [Ready,initial,beginCapacity,Trio.ok,Good,Memory]; grind
  exact within fit pos ready (fun _ _ => rfl) i

/-- All triples whose slowest speed is at least the middle speed divided by
    sqrt(2). The largest speed can be arbitrarily close to the other two. -/
theorem wide_cone (b : K) (pb : 0 < b) (sq : b*b = 2) :
    ∀ a c : K, 1 ≤ b*a → a ≤ 1 → 1 ≤ c →
      ∃ A : List K → Lane, ∀ l : List K, (∀ z ∈ l, 0 < z) →
         Feasible [a,1,c] l → ∀ i, load A [] l i ≤ b * speeds a c i := by
  intro a c lo hi hc
  have bo := bounds pb sq
  have ba := OrderedRing.mul_le_mul_of_nonneg_left hi (show 0 ≤ b by grind)
  have bc := OrderedRing.mul_le_mul_of_nonneg_left hc (show 0 ≤ b by grind)
  have pa : 0 < a := by
    apply Classical.byContradiction; intro ne
    have := OrderedRing.mul_le_mul_of_nonneg_left (show a ≤ 0 by grind) (show 0 ≤ b by grind)
    grind
  by_cases easy : a+1+c ≤ b+b*c
  · have big : tot (large (b*a)) [a,1,c] ≤ b*c := by
      have := OrderedRing.mul_le_mul_of_nonneg_left hc (show 0 ≤ b-1 by grind)
      simp only [tot,large]; grind
    exact ⟨cross b (b*a),crossing_bound (by grind) (by grind) easy big⟩
  · obtain ⟨e,rfl,rfl,hA,hB,hC⟩ := mk_region pb sq pa hi hc (by grind)
    refine ⟨active e,?_⟩
    intro l pos fit i
    have lim := active_bound e pos fit i
    cases i <;> simp only [speeds,beginCapacity] at * <;> grind

#check wide_cone
#print axioms active
#print axioms active_bound
#print axioms wide_cone
end Frontier
end Stretch
