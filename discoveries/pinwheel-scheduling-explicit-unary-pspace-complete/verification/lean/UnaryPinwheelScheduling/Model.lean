import UnaryPinwheelScheduling.Decider
open UnaryPinwheel Stack
namespace Machine

/-- A finite-control machine with three ordinary stacks and one unary stack.
    One instruction tests only the control and four top symbols, then changes the
    control and performs at most one elementary operation per stack. -/
structure Program (Q A G : Type) where
  init : Q
  input : Bool → A
  out : Q → Option Bool
  table : Q → Option A → Option A → Option G → Bool →
    Q × Op A × Op A × Op G × Op Unit

structure Config (Q A G : Type) where
  pc : Q
  w : List A
  r : List A
  k : List G
  d : ℕ

variable {Q A G : Type}
abbrev State := Config Q A G
variable (M : Program Q A G)
def start (v : Word) : Config Q A G := ⟨M.init,v.map M.input,[],[],0⟩
def used (x : Config Q A G) := x.w.length + x.r.length + x.k.length + x.d
def move (a : Q × Op A × Op A × Op G × Op Unit) (x : Config Q A G) : Config Q A G :=
  ⟨a.1,a.2.1.onList x.w,a.2.2.1.onList x.r,a.2.2.2.1.onList x.k,unary a.2.2.2.2 x.d⟩
def instruction (x : Config Q A G) :=
  M.table x.pc x.w.head? x.r.head? x.k.head? (decide (x.d = 0))
def step (x : Config Q A G) : Config Q A G :=
  if M.out x.pc = none then move (instruction M x) x else x
def orbit (v : Word) : ℕ → Config Q A G
  | 0 => start M v
  | i+1 => step M (orbit v i)
def Halts (v : Word) (B : ℕ) (b : Bool) :=
  ∃ t, M.out (orbit M v t).pc = some b ∧ ∀ i ≤ t, used (orbit M v i) ≤ B
def Decides (L : Word → Prop) (c d : ℕ) :=
  ∀ v, ∃ b, Halts M v (c*(v.length+1)^d) b ∧ (b = true ↔ L v)
def PSPACE (L : Word → Prop) :=
  ∃ (Q A G : Type) (_ : Fintype Q) (_ : Fintype A) (_ : Fintype G)
    (M : Program Q A G) (c d : ℕ), Decides M L c d

lemma steady (v : Word) (i : ℕ) {b} (h : M.out (orbit M v i).pc = some b) :
    ∀ j ≥ i, orbit M v j = orbit M v i := by
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [orbit,ih,step,h];simp

def decider : Program PC Cell Frame where
  init := .load
  input v := ⟨v,false,false,false⟩
  out
    | .done b => some b
    | _ => none
  table p w r k d :=
    let a := Stack.table p w r k d
    (a.pc,a.w,a.r,a.k,a.d)

def emb (z : Cfg) : Config PC Cell Frame := ⟨z.pc,z.w,z.r,z.k,z.d⟩

lemma emb_step (z : Cfg) : step decider (emb z) = emb (Stack.step z) := by
  rcases z with ⟨p,w,r,k,d⟩
  cases p <;> rfl

lemma simulate {B : ℕ} {x y : Cfg} (tr : Trace B x y) (v : Word)
    (i : ℕ) (h : orbit decider v i = emb x) :
    ∃ t, orbit decider v t = emb y ∧ ∀ j, i ≤ j → j ≤ t → used (orbit decider v j) ≤ B := by
  induction tr generalizing i with
  | stop b =>
    exact ⟨i,h,fun j a c => by rw [le_antisymm c a,h];exact b⟩
  | @more x y z b e _ ih =>
    obtain ⟨t,g,f⟩ := ih (i+1) (by rw [orbit,h,emb_step,e])
    refine ⟨t,g,fun j a c => ?_⟩
    rcases a.eq_or_lt with rfl|lt
    · rw [h];exact b
    · exact f j lt c

theorem membership : PSPACE PW := by
  refine ⟨PC,Cell,Frame,inferInstance,inferInstance,inferInstance,decider,3,2,fun v => ?_⟩
  obtain ⟨b,tr,e⟩ := Stack.decides v
  obtain ⟨t,g,h⟩ := simulate tr v 0 rfl
  exact ⟨b,⟨t,by rw [g];rfl,fun i => h i (Nat.zero_le _)⟩,e⟩
end Machine
#print axioms Machine.membership
