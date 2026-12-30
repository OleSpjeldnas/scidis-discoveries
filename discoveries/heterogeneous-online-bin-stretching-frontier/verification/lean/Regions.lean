import Protect
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Stretch
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
namespace Frontier
open Lower Lower.Lane

namespace Extra

variable {a c x y z p q t u v F B C U : K} {js : List K} {f : Lane → K} {o : Trio}

variable {s : Sizes K}

def observe (s : Sizes K) (f : Lane → K) (o : Trio) (phase : Mode) : List K → Lane
  | [] => .fast
  | p::js =>
    let m := choose s f o phase p
    if js.isEmpty then m.target
    else observe s (debit f m.target p) m.order m.phase js

theorem within {o : Trio} {f : Lane → K} {phase : Mode} {A : List K → Lane}
    {history : List K} (fit : Fits s js) (pos : ∀ p ∈ js, 0 < p)
    (ready : Sound s phase f o js)
    (agrees : ∀ p l, A (history ++ p::l) = observe s f o phase (p::l)) (i : Lane) :
    load A history js i ≤ f i := by
  induction js generalizing f o phase history with
  | nil =>
    have cover : i = o.i ∨ i = o.j ∨ i = o.k := by
      have dist := ready.1
      obtain ⟨a,b,c⟩ := o
      change a ≠ b ∧ a ≠ c ∧ b ≠ c at dist
      grind [cases Lane]
    have h := ready.2.2
    simp only [load] at *; grind
  | cons p js ih =>
    let m := choose s f o phase p
    have next : Sound s m.phase (debit f m.target p) m.order js := one_step fit pos ready
    have action : A (history ++ [p]) = m.target := by
      rw [agrees]
      simp only [observe,List.isEmpty_nil,ite_true,m]
    have tail : ∀ r l, A ((history++[p]) ++ r::l) =
        observe s (debit f m.target p) m.order m.phase (r::l) := by
      intro r l
      rw [List.append_assoc,List.singleton_append,agrees]
      simp only [observe,List.isEmpty_cons,Bool.false_eq_true,ite_false,m]
    have w := ih (Feasible.tail fit) (List.forall_mem_cons.mp pos).2 next tail
    rw [load,action]
    unfold debit at w
    grind


def start (s : Sizes K) : Lane → K
  | .right => s.A
  | .left => s.B
  | .fast => s.C

def Covers (s : Sizes K) : Prop :=
  1 ≤ s.U ∧ s.B ≤ s.U ∨
  s.A+1 ≤ s.U ∨
  s.c ≤ s.B ∧ 2*s.A+s.B ≤ 2*s.U ∨
  s.c ≤ s.U ∧ s.c ≤ 3 ∧ s.A < 1 ∧ 2*s.A+s.a ≤ 2*s.U ∨
  Far s

def begin (s : Sizes K) : Trio × Mode :=
  if 1 ≤ s.U ∧ s.B ≤ s.U then (initial.xy,.cross)
  else if s.A+1 ≤ s.U then (initial,.fill)
  else if s.c ≤ s.B ∧ 2*s.A+s.B ≤ 2*s.U then (initial,.half)
  else if s.c ≤ s.U ∧ s.c ≤ 3 ∧ s.A < 1 ∧ 2*s.A+s.a ≤ 2*s.U then (initial,.near)
  else (initial,.far)

def policy (s : Sizes K) : List K → Lane :=
  observe s (start s) (begin s).1 (begin s).2

theorem covered (ok : Covers s) (fit : Fits s js) (pos : ∀ w ∈ js, 0 < w)
    (i : Lane) : load (policy s) [] js i ≤ start s i := by
  have := s.basic; have := s.slack; have := fit.work
  have st : Sound s (begin s).2 (start s) (begin s).1 js := by
    have := fit.giant (t:=s.B) (by grind); have := fit.giant (t:=1) (by grind)
    have lim : ∀ w ∈ js, w ≤ s.c := fun _ mw => fit.bound mw
    unfold Covers Far at ok
    unfold begin
    split
    · simp only [Sound,Case,start,initial,Trio.xy,Trio.ok]; grind
    split
    · simp only [Sound,Case,start,initial,Trio.ok]; grind
    split
    · simp only [Sound,Case,start,initial,Trio.ok]; grind
    split
    · simp only [Sound,Case,start,initial,Trio.ok]; grind
    · simp only [Sound,Case,start,initial,Trio.ok,Far]; grind
  exact within fit pos st (fun _ _ => rfl) i

def coveredRatios (a b c : K) : Prop :=
  let A := b*a
  let C := b*c
  let U := A+b+C-(a+1+c)
  b ≤ U ∨ A+1 ≤ U ∨ (c ≤ b ∧ 2*A+b ≤ 2*U) ∨
  (c ≤ U ∧ c ≤ 3 ∧ A < 1 ∧ 2*A+a ≤ 2*U) ∨
  (A ≤ U ∧ 1 ≤ U ∧ c ≤ 1+U ∧ A+2 ≤ 2*U ∧
  (1+c ≤ C+A ∨ 2+c ≤ C+U) ∧ 2*c ≤ 3*U ∧ c ≤ 3)

def Solved (a b c : K) : Prop :=
  ∃ A : List K → Lane, ∀ l : List K, (∀ z ∈ l, 0 < z) →
    Feasible [a,1,c] l → ∀ i, load A [] l i ≤ b * speeds a c i

theorem union_bound (b : K) (pb : 0 < b) (sq : b*b=2)
    (a c : K) (pa : 0 < a) (ha : a ≤ 1) (hc : 1 ≤ c)
    (area : 1 ≤ b*a ∨ coveredRatios a b c) : Solved a b c := by
  rcases area with e|extra
  · exact wide_cone b pb sq a c e ha hc
  have bo := bounds pb sq
  have ba := OrderedRing.mul_le_mul_of_nonneg_left (show 1 ≤ b by grind) (show 0 ≤ a by grind)
  have bc := OrderedRing.mul_le_mul_of_nonneg_left (show 1 ≤ b by grind) (show 0 ≤ c by grind)
  have bc' := OrderedRing.mul_le_mul_of_nonneg_left hc (show 0 ≤ b by grind)
  let s : Sizes K := ⟨a,c,b*a,b,b*c,b*a+b+b*c-(a+1+c),by grind,by grind⟩
  have ok : Covers s := by
    simp only [Covers,Far,s,coveredRatios] at *; grind
  refine ⟨policy s,?_⟩
  intro l pos fit i
  have h := covered ok fit pos i
  cases i <;> simp only [speeds,start,s] at * <;> grind

#check union_bound
#print axioms policy
#print axioms union_bound
end Extra
end Frontier
end Stretch
