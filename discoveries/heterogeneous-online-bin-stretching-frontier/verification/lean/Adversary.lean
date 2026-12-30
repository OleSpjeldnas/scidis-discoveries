import Three
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace Stretch.Trap
open Lower Lower.Lane
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
variable {a b c x y z p q t u v w A B C U : K} {d e f g h k : K} {past js : List K}


def Outcome (a b : K) (l : List K) :=
  l.length ≤ 6 ∧ (∀ w ∈ l, 1 ≤ 5*w) ∧ Feasible [a,1,b] l

theorem pack3 {l r t : List K} (size : js.length ≤ 6)
    (pos : ∀ w ∈ js, 1 ≤ 5*w)
    (perm : (l++r++t).Perm js) (lo : mass l ≤ a) (mid : mass r ≤ 1)
    (hi : mass t ≤ b) : Outcome a b js := by
  refine ⟨size,pos,[⟨a,l⟩,⟨1,r⟩,⟨b,t⟩],.refl _,?_,?_,?_⟩
  · simpa [List.append_assoc] using perm
  · intro u mu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mu
    rcases mu with rfl|rfl|rfl <;> assumption
  intro u mu w mw
  have key : w ∈ js := by
    apply perm.mem_iff.mp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mu
    rcases mu with rfl|rfl|rfl <;> simp_all
  have := pos w key
  grind

def Doom (a b : K) (past : List K) (x y z : K) :=
  ∀ P : List K → Lane, ∃ tail, Outcome a b (past++tail) ∧
    (x ≤ load P past tail right ∨ y ≤ load P past tail left ∨ z ≤ load P past tail fast)

theorem single (ok : Outcome a b (past++[p])) (xp : x ≤ p) (yp : y ≤ p) (zp : z ≤ p) :
    Doom a b past x y z := by
  intro P
  refine ⟨[p],ok,?_⟩
  cases hP : P (past++[p]) <;> simp [load,sent,hP] <;> grind

theorem pair (ok : Outcome a b (past++[p,q]))
    (xp : x ≤ p) (xq : x ≤ q) (yp : y ≤ p) (yq : y ≤ q) (zz : z ≤ p+q) :
    Doom a b past x y z := by
  intro P
  refine ⟨[p,q],ok,?_⟩
  have hp := ok.2.1 p (by simp); have hq := ok.2.1 q (by simp)
  simp only [load,sent]
  cases h₁ : P (past++[p]) <;> cases h₂ : P (past++[p]++[q]) <;> grind

theorem branch (i : Doom a b (past++[p]) (x-p) y z)
    (j : Doom a b (past++[p]) x (y-p) z)
    (k : Doom a b (past++[p]) x y (z-p)) :
    Doom a b past x y z := by
  intro P
  cases hP : P (past++[p]) with
  | right =>
    obtain ⟨l,ok,w⟩ := i P
    refine ⟨p::l,by simpa using ok,?_⟩
    simp only [load,hP,sent]; grind
  | left =>
    obtain ⟨l,ok,w⟩ := j P
    refine ⟨p::l,by simpa using ok,?_⟩
    simp only [load,hP,sent]; grind
  | fast =>
    obtain ⟨l,ok,w⟩ := k P
    refine ⟨p::l,by simpa using ok,?_⟩
    simp only [load,hP,sent]; grind

theorem zero_load (P : List K → Lane) (pos : ∀ w ∈ js, 1 ≤ 5*w) (i : Lane) :
    0 ≤ load P past js i := by
  induction js generalizing past with
  | nil => simp [load]
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.forall_mem_cons.mp pos
    have := ih (past:=past++[p]) hl
    simp only [load,sent]; grind

theorem force (xp : x ≤ p)
    (j : Doom a b (past++[p]) x (y-p) z)
    (k : Doom a b (past++[p]) x y (z-p)) :
    Doom a b past x y z := by
  apply branch _ j k
  intro P
  obtain ⟨l,ok,_⟩ := j P
  refine ⟨l,ok,.inl ?_⟩
  have := zero_load (past:=past++[p]) (js:=l) P
    (fun w m => ok.2.1 w (List.mem_append_right _ m)) right
  grind

#print axioms force
#print axioms pair
end Stretch.Trap
