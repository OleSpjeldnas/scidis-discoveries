import ScalarMpc.Reduction
/-! A radius W rule receives an entire contiguous physical window in
left-to-right order and returns the rewritten cells and a new cut. -/
namespace ScalarMpc.Register
noncomputable section
variable {S A : Type} [Fintype A] {W : ℕ}

def fullRead (A : Type) (n : ℕ) : Read (Fin n → A) A :=
  ⟨List.ofFn,fun _ _ h => List.ofFn_injective h,by simp⟩

structure Shift (S A : Type) (W : ℕ) where
  next : S
  cells : List A
  size : cells.length = W + (W+1)
  cut : ℕ
  inside : cut ≤ W + W

def Shift.write (s : Shift S A W) : Write S A :=
  ⟨s.next,(s.cells.take s.cut).reverse,s.cells.drop s.cut⟩

structure Radius (S A : Type) [Fintype A] (W : ℕ) where
  rule : S → List A → Option (Shift S A W)
  blank : A
  least : label blank = 0
  observeL : S
  observeR : S

namespace Radius
variable (R : Radius S A W)

def machine : Machine S A (Fin W → A) (Fin (W+1) → A) where
  l := fullRead A W
  r := fullRead A (W+1)
  transition s i j := (R.rule s ((List.ofFn i).reverse ++ List.ofFn j)).map Shift.write
  balance := by
    intro s i j w hw
    obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp hw
    simp [Shift.write,fullRead,z.size]
    omega
  blank := R.blank
  hblank := R.least
  observeL := R.observeL
  observeR := R.observeR

def Action (n : ℕ) (x y : Conf S A) :=
  (x.state = R.observeL → ¬ Stack.report R.blank n x.left) ∧
  (x.state = R.observeR → ¬ Stack.report R.blank n x.right) ∧
  ∃ (l r : List A) (z : Shift S A W) (u v : Stream' A),
    l.length = W ∧ r.length = W+1 ∧ R.rule x.state (l.reverse ++ r) = some z ∧
    x.left = cat l u ∧ x.right = cat r v ∧
    y = ⟨z.next,cat (z.cells.take z.cut).reverse u,cat (z.cells.drop z.cut) v⟩

omit [Fintype A] in
lemma word {l : List A} {n : ℕ} (h : l.length = n) : ∃ i : Fin n → A, List.ofFn i = l := by
  subst n
  exact ⟨l.get,List.ofFn_get l⟩

theorem exact_step (n : ℕ) : R.machine.Step n = R.Action n := by
  funext x y
  apply propext
  constructor
  · rintro ⟨hl,hr,i,j,w,u,v,h,e,f,rfl⟩
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hl,hr,List.ofFn i,List.ofFn j,z,u,v,by simp,by simp,hz,e,f,rfl⟩
  · rintro ⟨hl,hr,l,r,z,u,v,hk,hm,hz,e,f,rfl⟩
    obtain ⟨i,rfl⟩ := word hk
    obtain ⟨j,rfl⟩ := word hm
    exact ⟨hl,hr,i,j,z.write,u,v,Option.map_eq_some_iff.mpr ⟨z,hz,rfl⟩,e,f,rfl⟩

theorem reduction [Fintype S] :
    ∃ (g : ℕ → ℕ) (m : ℕ), Primrec g ∧ ∀ n,
      ∃ (D : MPCInstance) (T : Vec3 → Vec3), Presents (g n) D ∧ D.m = m ∧
        D.Realizes T ∧ (∀ i, D.h i = 0) ∧ (∀ i, D.d i = -1) ∧ D.b = ![0,0,1] ∧
        (IsGAS T ↔ ¬ Orbit (R.Action n)) := by
  let _ : Nonempty A := ⟨R.blank⟩
  simpa only [R.exact_step] using R.machine.reduction

end Radius
end
end ScalarMpc.Register
#print axioms ScalarMpc.Register.Radius.exact_step
#print axioms ScalarMpc.Register.Radius.reduction
