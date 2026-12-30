import Coverage
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace Stretch.Frontier.Extra
open Lower Lower.Lane
namespace New
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
variable {s : Sizes K} {a b c x y z p q t u v w A B C U : K} {js : List K}

variable {M : Type}
inductive Order3 where | xyz | yxz | xzy | zxy
def turn (o : Trio) : Order3 → Trio
  | .xyz => o
  | .yxz => o.xy
  | .xzy => o.yz
  | .zxy => o.yz.xy

structure Action (M : Type) where
  bin : Lane
  order : Order3
  state : M ⊕ Mode

def runX (m : M) : Action M := ⟨right,.xyz,.inl m⟩
def runY (m : M) : Action M := ⟨left,.xyz,.inl m⟩
def runZ (m : M) : Action M := ⟨fast,.xyz,.inl m⟩
def restY : Action M := ⟨left,.xyz,.inr .rest⟩
def restZ : Action M := ⟨fast,.xzy,.inr .rest⟩
def crossY : Action M := ⟨left,.yxz,.inr .cross⟩
def crossZ : Action M := ⟨fast,.zxy,.inr .cross⟩
def crossXY : Action M := ⟨left,.xyz,.inr .cross⟩
def crossXZ : Action M := ⟨fast,.xzy,.inr .cross⟩

abbrev Rule (K M : Type) := M → K → K → K → K → Action M
abbrev Inv (K M : Type) := M → K → K → K → List K → Prop

def Live (s : Sizes K) (I : Inv K M) (m : M ⊕ Mode) (x y z : K) (js : List K) : Prop :=
  match m with
  | .inl n => I n x y z js
  | .inr n => Case s n x y z js

def AfterMove (s : Sizes K) (I : Inv K M) (x y z p : K) (js : List K) (r : Action M) : Prop :=
  let a := if r.bin = right then x-p else x
  let b := if r.bin = left then y-p else y
  let c := if r.bin = fast then z-p else z
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
  match r.order with
  | .xyz => Live s I r.state a b c js
  | .yxz => Live s I r.state b a c js
  | .xzy => Live s I r.state a c b js
  | .zxy => Live s I r.state c a b js

def Correct (s : Sizes K) (I : Inv K M) (R : Rule K M) : Prop :=
  ∀ (m : M) (x y z p : K) (js : List K), 0 ≤ x → 0 ≤ y → 0 ≤ z →
    Fits s (p::js) → 0 < p → (∀ w ∈ js, 0 < w) → p + mass js ≤ x+y+z-s.U →
    I m x y z (p::js) → AfterMove s I x y z p js (R m x y z p)

def realBin (o : Trio) : Lane → Lane
  | right => o.i
  | left => o.j
  | fast => o.k

def policyAt (s : Sizes K) (R : Rule K M) (f : Lane → K) (o : Trio) (m : M ⊕ Mode) : List K → Lane
  | [] => fast
  | p::l =>
    match m with
    | .inr n => observe s f o n (p::l)
    | .inl n =>
      let r := R n (f o.i) (f o.j) (f o.k) p
      let d := realBin o r.bin
      if l.isEmpty then d else policyAt s R (debit f d p) (turn o r.order) r.state l

def ReadyNow (s : Sizes K) (I : Inv K M) (m : M ⊕ Mode) (f : Lane → K) (o : Trio) (js : List K) :=
  o.ok ∧ mass js ≤ f o.i+f o.j+f o.k-s.U ∧ 0 ≤ f o.i ∧ 0 ≤ f o.j ∧ 0 ≤ f o.k ∧
    Live s I m (f o.i) (f o.j) (f o.k) js

variable {f : Lane → K} {o : Trio} {I : Inv K M} {R : Rule K M} {m : M ⊕ Mode}

theorem reorder (r : Action M) (ok : o.ok) (vol : p+mass js ≤ f o.i+f o.j+f o.k-s.U)
    (h : AfterMove s I (f o.i) (f o.j) (f o.k) p js r) :
    ReadyNow s I r.state (debit f (realBin o r.bin) p) (turn o r.order) js := by
  obtain ⟨ij,ik,jk⟩ := ok
  have ji := Ne.symm ij; have ki := Ne.symm ik; have kj := Ne.symm jk
  obtain ⟨d,t,n⟩ := r
  cases d <;> cases t <;>
    simp [AfterMove,ReadyNow,realBin,turn,Trio.ok,Trio.xy,Trio.yz,debit,sent,
      ij,ik,jk,ji,ki,kj,noDebit] at * <;> grind

theorem engine_bound {P : List K → Lane} {past : List K} (safe : Correct s I R)
    (fit : Fits s js) (pos : ∀ w ∈ js, 0 < w) (ready : ReadyNow s I m f o js)
    (same : ∀ w l, P (past++w::l)=policyAt s R f o m (w::l)) (i : Lane) :
    load P past js i ≤ f i := by
  induction js generalizing past m f o with
  | nil =>
    obtain ⟨⟨ij,ik,jk⟩,_,aa,bb,cc,_⟩ := ready
    have cover : i = o.i ∨ i = o.j ∨ i = o.k := by
      obtain ⟨a,b,c⟩ := o
      change a ≠ b at ij
      change a ≠ c at ik
      change b ≠ c at jk
      grind [cases Lane]
    simp only [load]
    grind
  | cons p js ih =>
    cases m with
    | inr n =>
      exact within (s:=s) (phase:=n) (o:=o) fit pos ready (by
        intro w l; rw [same]; rfl) i
    | inl n =>
      obtain ⟨pp,pl⟩ := List.forall_mem_cons.mp pos
      obtain ⟨ok,vol,hx,hy,hz,inv⟩ := ready
      let r := R n (f o.i) (f o.j) (f o.k) p
      let d := realBin o r.bin
      have st := reorder r ok (s:=s) (p:=p) (js:=js) (f:=f) vol
        (safe n _ _ _ p js hx hy hz fit pp pl vol inv)
      have act : P (past++[p]) = d := by rw [same]; rfl
      have eq : ∀ w l, P ((past++[p])++w::l) =
          policyAt s R (debit f d p) (turn o r.order) r.state (w::l) := by
        intro w l; rw [List.append_assoc,List.singleton_append,same]; rfl
      have lim := ih (Feasible.tail fit) pl st eq
      rw [load,act]
      unfold debit at lim
      dsimp [d] at *
      grind

def strategy (s : Sizes K) (R : Rule K M) (n : M) := policyAt s R (start s) initial (.inl n)

theorem solved {n : M} (safe : Correct s I R)
    (ini : ∀ l, Fits s l → I n s.A s.B s.C l)
    (hA : s.A=b*s.a) (hB : s.B=b) (hC : s.C=b*s.c) : Solved s.a b s.c := by
  refine ⟨strategy s R n,?_⟩
  intro l pos fit i
  have fs : Fits s l := fit
  have := fs.work; have := s.slack; have := s.basic
  have init : ReadyNow s I (.inl n) (start s) initial l := by
    have := ini l fit
    simp only [ReadyNow,Live,initial,start,Trio.ok]; grind
  have h := engine_bound (P:=strategy s R n) (past:=[]) safe fs pos init (fun _ _ => rfl) i
  cases i <;> simp only [start,speeds] at * <;> grind

#print axioms strategy
#print axioms solved
end New
end Stretch.Frontier.Extra
