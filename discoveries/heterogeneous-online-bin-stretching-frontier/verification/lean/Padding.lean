import LowerBound
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace Stretch.Trap
open Lower Lower.Lane
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
variable {a b c x y z p q t u v w A B C U : K} {d e f g h k : K} {past js : List K}

variable {n : Nat}

inductive Slot (n : Nat) where
  | original (i : Lane)
  | extra (j : Fin n)
  deriving DecidableEq

def size (a b : K) : Slot n → K
  | .original i => speeds a b i
  | .extra _ => 1/10

def caps (a b : K) (n : Nat) := a :: 1 :: b :: List.replicate n (1/10 : K)

theorem padded (ok : Feasible [a,1,b] js) (n : Nat) :
    Feasible (caps a b n) js := by
  induction n with
  | zero => exact ok
  | succ n ih =>
    obtain ⟨bs,pack⟩ := ih
    refine ⟨⟨1/10,[]⟩::bs,?_,pack.jobs_eq,?_,?_⟩
    · have h : ((1/10 : K)::caps a b n).Perm (caps a b (n+1)) :=
        (List.perm_middle (a:=(1/10 : K)) (l₁:=[a,1,b])
          (l₂:=List.replicate n (1/10 : K))).symm
      exact (List.Perm.cons _ pack.caps_eq).trans h
    · intro d md
      rcases List.mem_cons.mp md with rfl|m
      · change (0:K) ≤ 1/10; grind
      exact pack.fit _ m
    intro d md
    rcases List.mem_cons.mp md with rfl|m
    · simp
    exact pack.nonneg _ m

def ledger (P : List K → Slot n) (past : List K) : List K → Slot n → K
  | [], _ => 0
  | p::l, i => (if P (past++[p]) = i then p else 0) + ledger P (past++[p]) l i

def project (P : List K → Slot n) (hist : List K) : Lane :=
  match P hist with
  | .original i => i
  | .extra _ => right

theorem nn (P : List K → Slot n) (hp : ∀ w ∈ js, 1 ≤ 5*w) (i : Slot n) :
    0 ≤ ledger P past js i := by
  induction js generalizing past with
  | nil => simp [ledger]
  | cons p l ih =>
    obtain ⟨pp,pl⟩ := List.forall_mem_cons.mp hp
    have := ih (past:=past++[p]) pl
    rw [ledger]; grind

theorem coincide (P : List K → Slot n) (hp : ∀ w ∈ js, 1 ≤ 5*w)
    (tiny : ∀ j, ledger P past js (.extra j) < 1/5) (i : Lane) :
    ledger P past js (.original i) = load (project P) past js i := by
  induction js generalizing past with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨pp,pl⟩ := List.forall_mem_cons.mp hp
    cases hd : P (past++[p]) with
    | extra j =>
      have := nn (past:=past++[p]) P pl (.extra j)
      have h := tiny j
      simp only [ledger,hd,ite_true] at h
      grind
    | original j =>
      have sm : ∀ k, ledger P (past++[p]) l (.extra k) < 1/5 := by
        intro k
        have h := tiny k
        simp [ledger,hd] at h; grind
      rw [ledger,load,ih pl sm]
      simp [hd,sent,project]

theorem all_counts (hb : Range b) (P : List K → Slot n) :
    (∀ i : Slot n, 0 < size (small b) b i) ∧
    ∃ l, l.length ≤ 6 ∧ (∀ w ∈ l, 0 < w) ∧ Feasible (caps (small b) b n) l ∧
      ∃ i, b * size (small b) b i ≤ ledger P [] l i := by
  obtain ⟨sa,_,positive,_⟩ := geometry hb
  constructor
  · intro i
    cases i with
    | original j => cases j <;> simp only [size,speeds] <;> grind
    | extra j => simp only [size]; grind
  obtain ⟨l,⟨len,pos,ok⟩,i,over⟩ := three hb (project P)
  refine ⟨l,len,(by intro w mw; have := pos w mw; grind),padded ok n,?_⟩
  by_cases tiny : ∀ j, ledger P [] l (.extra j) < 1/5
  · exact ⟨.original i,by rw [coincide P pos tiny]; exact over⟩
  obtain ⟨j,hj⟩ := Classical.not_forall.mp tiny
  refine ⟨.extra j,?_⟩
  unfold Range at hb
  simp only [size]; grind

theorem rational_all_counts (P : List K → Slot n) :
    (∀ i : Slot n, 0 < size (small rationalBound) (rationalBound : K) i) ∧
    ∃ l, l.length ≤ 6 ∧ (∀ w ∈ l, 0 < w) ∧
      Feasible (caps (small rationalBound) rationalBound n) l ∧
      ∃ i, rationalBound * size (small rationalBound) rationalBound i ≤ ledger P [] l i :=
  all_counts rationalOK P

#print axioms all_counts
#print axioms rational_all_counts
end Stretch.Trap
