import ScalarMpc.ScanFinite

namespace ScalarMpc.Register.Scan.Tape
open Classical
noncomputable section
variable {Q A : Type} {N : ℕ} (T : Tape Q A N) (P : Program Q N)

/-- Keep the additional rightmost cell untouched. This also ensures that the
cut stays strictly before the end of the physical window. -/
def FitsWindow (s : State Q N) (w : List A) (z : Shift (State Q N) A (N+2)) :=
  ∀ l r : List A, l.length = N+2 → r.length = N+2+1 → w = l.reverse ++ r →
  ∀ u v, T.tick P ⟨s,cat l u,cat r v⟩ =
    ⟨z.next,cat (z.cells.take z.cut).reverse u,cat (z.cells.drop z.cut) v⟩

lemma hasWindow [Fintype A] (s : State Q N) (l r : List A) (hl : l.length = N+2) (hr : r.length = N+2+1) :
    ∃ z, T.FitsWindow P s (l.reverse ++ r) z := by
  have he : (r.take (N+2)).length = N+2 := by simp [hr]
  have hf : (r.drop (N+2)).length = 1 := by simp [hr]
  obtain ⟨z,hz,h⟩ := T.finiteRule P s l (r.take (N+2)) hl he
  refine ⟨⟨z.next,z.left.reverse ++ (z.right ++ r.drop (N+2)),by
    simp only [List.length_append,List.length_reverse,hf]; omega,z.left.length,by omega⟩,?_⟩
  intro p q hp _ hw u v
  have hp' : p = l := by
    have hh := congrArg (List.take (N+2)) hw
    have e (x y : List A) (hx : x.length = N+2) : (x.reverse ++ y).take (N+2) = x.reverse :=
      by rw [← show x.reverse.length = N+2 by simp [hx],List.take_left]
    rw [e l r hl,e p q hp] at hh
    simpa using congrArg List.reverse hh.symm
  subst p
  have hq := List.append_cancel_left hw
  subst q
  change T.tick P _ = ⟨z.next,
    cat ((z.left.reverse ++ (z.right ++ r.drop (N+2))).take z.left.length).reverse u,
    cat ((z.left.reverse ++ (z.right ++ r.drop (N+2))).drop z.left.length) v⟩
  rw [← show z.left.reverse.length = z.left.length from List.length_reverse,List.take_left,List.drop_left,List.reverse_reverse,cat_append]
  simpa only [← cat_append,List.take_append_drop] using h u (cat (r.drop (N+2)) v)

variable [Fintype A]
def radius (h : label T.b = 0) : Radius (State Q N) A (N+2) where
  rule s w := if hz : ∃ z, T.FitsWindow P s w z then some hz.choose else none
  blank := T.b
  least := h
  observeL := (false,.ready P.report)
  observeR := (true,.ready P.report)

theorem exact_radius (h : label T.b = 0) (n : ℕ) : (T.radius P h).Action n = T.step P n := by
  funext x y
  apply propext
  obtain ⟨s,l,r⟩ := x
  constructor
  · rintro ⟨a,b,p,q,z,u,v,hp,hq,hz,hl,hr,rfl⟩
    change l = cat p u at hl
    change r = cat q v at hr
    subst l r
    have e := T.hasWindow P s p q hp hq
    simp only [radius,dite_eq_left e,Option.some.injEq] at hz
    subst z
    exact ⟨⟨a,b⟩,e.choose_spec p q hp hq rfl u v⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    obtain ⟨i,u,rfl⟩ := cutWord (N+2) l
    obtain ⟨j,v,rfl⟩ := cutWord (N+2+1) r
    have e := T.hasWindow P s (List.ofFn i) (List.ofFn j) (by simp) (by simp)
    exact ⟨a,b,_,_,e.choose,u,v,by simp,by simp,by simp only [radius,dite_eq_left e],
      rfl,rfl,e.choose_spec _ _ (by simp) (by simp) rfl u v⟩
end
end ScalarMpc.Register.Scan.Tape
#print axioms ScalarMpc.Register.Scan.Tape.exact_radius
