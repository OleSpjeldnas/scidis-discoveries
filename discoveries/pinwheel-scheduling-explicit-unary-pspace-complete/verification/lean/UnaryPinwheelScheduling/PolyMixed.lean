import UnaryPinwheelScheduling.PolyAnchors
noncomputable section
namespace PolyBridge.Free.Solid
open UnaryPinwheel Win
open scoped Classical
set_option maxHeartbeats 1000000
variable {c : PrescribedCalendar} (S : Solid c)

def A (x k : Name c) (r : Fin (X c)) :=
  ∃ i, S.column (ax x i) = k ∧ res (xp c).pos (S.θ (ax x i)) = r
def B (x k : Name c) (r : Fin (Y c)) :=
  ∃ i, S.column (ay x i) = k ∧ res (yp c).pos (S.θ (ay x i)) = r

lemma ya_inj (x : Name c) : Function.Injective (ay x) := by
  intro i j he
  have h := eq_of_heq (Sigma.mk.inj he).2
  have h2 : plus i.2 = plus j.2 := (Sigma.mk.inj h).1
  have hi := plus_inj h2
  rcases i with ⟨a,b⟩;rcases j with ⟨d,e⟩
  change b = e at hi;subst e
  have hh := Sum.inl.inj (eq_of_heq (Sigma.mk.inj h).2)
  exact Prod.ext (Fin.ext (congrArg Fin.val hh)) rfl

lemma many (x : Name c) : Y c-1 ≤ Fintype.card {u : Name c × Fin (Y c) // S.B x u.1 u.2} := by
  let U := {u : Name c × Fin (Y c) // S.B x u.1 u.2}
  let f : IY x → U × Z c x := fun i =>
    (⟨(S.column (ay x i),res (yp c).pos (S.θ (ay x i))),i,rfl,rfl⟩,
      res (pp c x).pos (S.θ (ay x i)))
  have hi : Function.Injective f := by
    intro i j h
    have e := congrArg (fun z : U × Z c x => z.1.val) h
    have h1 := congrArg Prod.fst e
    have h2 := (res_eq (yp c).pos).1 (congrArg Prod.snd e)
    have h3 := (res_eq (pp c x).pos).1 (congrArg Prod.snd h)
    apply ya_inj x
    refine S.excl (i:=ay x i) (j:=ay x j) h1 (Int.ModEq.refl _) ?_
    rw [py,mod_prod (cop_lt (pp c x) (yp c).pos (yp_lt c x)).symm]
    exact ⟨h2,h3⟩
  have hc := Fintype.card_le_of_injective _ hi
  simp only [IY,Z,Fintype.card_prod,Fintype.card_fin] at hc
  have hg := (anchor_residue_counts (xp c).two_le (xy c) (yp_lt c x)).2.2.2
  by_contra hn
  have hl : Fintype.card U ≤ Y c-2 := Nat.le_sub_one_of_lt (lt_of_not_ge hn)
  exact (not_lt_of_ge (hc.trans (Nat.mul_le_mul_right _ hl))) hg

lemma same {x y : Name c} {a : ℕ} (ha : 0 < a) {i j : Hard c}
    (hi : per i = a * P c x) (hj : per j = a * P c y)
    (ix : i.1 = x) (jy : j.1 = y)
    (h : S.column i = S.column j) (g : res ha (S.θ i) = res ha (S.θ j)) : x = y := by
  by_contra hn
  obtain ⟨t,ht,hs⟩ := scaledCRT ha (pp c x).pos (pp c y).pos (ppair hn) ((res_eq ha).1 g)
  rw [←hi] at ht;rw [←hj] at hs
  exact hn (ix.symm.trans ((congrArg Sigma.fst (S.excl h ht hs)).trans jy))

theorem mixed : ∃ f : Name c ≃ Name c,
    ∀ x, (∃ r, S.A x (f x) r) ∧ (∃ s, S.B x (f x) s) := by
  apply shadows (xp c).two_le (xy c) S.A S.B _ S.many
  · intro x y k r h g
    obtain ⟨i,hi,u⟩ := h;obtain ⟨j,hj,v⟩ := g
    exact S.same _ (px x i) (px y j) rfl rfl (hi.trans hj.symm) (u.trans v.symm)
  · intro x y k r h g
    obtain ⟨i,hi,u⟩ := h;obtain ⟨j,hj,v⟩ := g
    exact S.same _ (py x i) (py y j) rfl rfl (hi.trans hj.symm) (u.trans v.symm)
  · intro x y k r s h g
    obtain ⟨i,hi,_⟩ := h;obtain ⟨j,hj,_⟩ := g
    exact S.xysep (hi.trans hj.symm)
  · intro x
    have := (xp c).two_le
    exact ⟨_,_,⟨0,by omega⟩,rfl,rfl⟩
end PolyBridge.Free.Solid
#print axioms PolyBridge.Free.Solid.mixed
