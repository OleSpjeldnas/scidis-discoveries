import ScalarMpc.Radius
namespace ScalarMpc.Register
noncomputable section
variable {S A : Type} [Fintype A] {W : ℕ}

lemma cat_append (l r : List A) (s : Stream' A) : cat (l ++ r) s = cat l (cat r s) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [cat,ih]

namespace Radius
variable (R : Radius S A W)

/-- A rule witness phrased as two outward-facing output words, independent
of what lies beyond the inspected region. -/
theorem apply_cut {s : S} {l r p q : List A} {z : Shift S A W}
    (hl : l.length = W) (hr : r.length = W+1)
    (hz : R.rule s (l.reverse ++ r) = some z)
    (hf : z.cells = p.reverse ++ q) (hc : z.cut = p.length)
    (u v : Stream' A) (n : ℕ) (ha : s ≠ R.observeL) (hb : s ≠ R.observeR) :
    R.Action n ⟨s,cat l u,cat r v⟩ ⟨z.next,cat p u,cat q v⟩ := by
  refine ⟨fun he => (ha he).elim, fun he => (hb he).elim, l,r,z,u,v,hl,hr,hz,rfl,rfl,?_⟩
  have ht : z.cut = p.reverse.length := by simp [hc]
  rw [hf,ht,List.take_left,List.drop_left,List.reverse_reverse]

theorem travel_right {s : S} {l r d : List A} {z : Shift S A W}
    (hl : l.length = W) (hr : (d++r).length = W+1)
    (hz : R.rule s (l.reverse ++ (d++r)) = some z)
    (hf : z.cells = l.reverse ++ (d++r)) (hc : z.cut = W+d.length)
    (u v : Stream' A) (n : ℕ) (ha : s ≠ R.observeL) (hb : s ≠ R.observeR) :
    R.Action n ⟨s,cat l u,cat d (cat r v)⟩ ⟨z.next,cat d.reverse (cat l u),cat r v⟩ := by
  rw [← cat_append,← cat_append]
  exact R.apply_cut hl hr hz (by simp [hf]) (by simp [hl,hc,Nat.add_comm]) u v n ha hb

theorem travel_left {s : S} {l r d : List A} {z : Shift S A W}
    (hl : (d++l).length = W) (hr : r.length = W+1)
    (hz : R.rule s ((d++l).reverse ++ r) = some z)
    (hf : z.cells = (d++l).reverse ++ r) (hc : z.cut = W-d.length)
    (u v : Stream' A) (n : ℕ) (ha : s ≠ R.observeL) (hb : s ≠ R.observeR) :
    R.Action n ⟨s,cat d (cat l u),cat r v⟩ ⟨z.next,cat l u,cat d.reverse (cat r v)⟩ := by
  rw [← cat_append,← cat_append]
  exact R.apply_cut hl hr hz (by simp [hf]) (by simp at hl; omega) u v n ha hb

end Radius
end
end ScalarMpc.Register
#print axioms ScalarMpc.Register.Radius.travel_right
#print axioms ScalarMpc.Register.Radius.travel_left
