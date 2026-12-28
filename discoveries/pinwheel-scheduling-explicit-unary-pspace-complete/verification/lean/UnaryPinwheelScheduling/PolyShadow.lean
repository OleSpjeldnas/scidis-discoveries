import UnaryPinwheelScheduling.PolyAxes
noncomputable section
namespace PolyBridge
open UnaryPinwheel
open scoped Classical
set_option maxHeartbeats 800000

/-- A family shadows every pair in any column shared by its two types.
    Otherwise one X stripe and at least Y-1 distinct Y stripes suffice. -/
theorem shadows {w X Y : ℕ} (_hx : 2 ≤ X) (hy : X < Y)
    (A : Fin w → Fin w → Fin X → Prop) (B : Fin w → Fin w → Fin Y → Prop)
    (ha : ∀ i, ∃ x r, A i x r)
    (hb : ∀ i, Y-1 ≤ Fintype.card {u : Fin w × Fin Y // B i u.1 u.2})
    (aa : ∀ i j x r, A i x r → A j x r → i = j)
    (bb : ∀ i j x r, B i x r → B j x r → i = j)
    (ab : ∀ i j x r s, A i x r → B j x s → i = j) :
    ∃ f : Fin w ≃ Fin w, ∀ i, (∃ r, A i (f i) r) ∧ (∃ s, B i (f i) s) := by
  let mixed := fun i x => (∃ r, A i x r) ∧ (∃ s, B i x s)
  let H := fun i (v : Fin w × Fin X × Fin Y) =>
    mixed i v.1 ∨ A i v.1 v.2.1 ∨ B i v.1 v.2.2
  have apart (i j : Fin w) (v : Fin w × Fin X × Fin Y) (u : H i v) (z : H j v) : i = j := by
    rcases u with ⟨⟨r,h⟩,⟨s,g⟩⟩|h|g <;> rcases z with ⟨⟨t,k⟩,⟨l,d⟩⟩|k|d
    · exact ab _ _ _ _ _ h d
    · exact (ab _ _ _ _ _ k g).symm
    · exact ab _ _ _ _ _ h d
    · exact ab _ _ _ _ _ h d
    · exact aa _ _ _ _ h k
    · exact ab _ _ _ _ _ h d
    · exact (ab _ _ _ _ _ k g).symm
    · exact (ab _ _ _ _ _ k g).symm
    · exact bb _ _ _ _ g d
  let T := fun i => {v // H i v}
  have total : (∑ i, Fintype.card (T i)) ≤ w * (X * Y) := by
    let f : (Σ i, T i) → Fin w × Fin X × Fin Y := fun u => u.2.val
    have hi : Function.Injective f := by
      rintro ⟨i,⟨v,h⟩⟩ ⟨j,⟨z,g⟩⟩ e
      change v = z at e;subst z
      have := apart i j v h g;subst j;rfl
    simpa only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin] using
      Fintype.card_le_of_injective _ hi
  have pure (i) (hn : ¬∃ x, mixed i x) : X*Y < Fintype.card (T i) := by
    obtain ⟨x,r,h⟩ := ha i
    let U := {u : Fin w × Fin Y // B i u.1 u.2}
    let f : Fin Y ⊕ (U × Fin X) → T i
      | .inl s => ⟨(x,r,s),.inr (.inl h)⟩
      | .inr (u,t) => ⟨(u.val.1,t,u.val.2),.inr (.inr u.2)⟩
    have hn' (u : U) : x ≠ u.val.1 := fun e =>
      hn ⟨u.val.1,⟨r,e ▸ h⟩,u.val.2,u.2⟩
    have hi : Function.Injective f := by
      rintro (s|⟨u,t⟩) (d|⟨v,a⟩) e <;>
        have he := congrArg Subtype.val e <;> simp only [f,Prod.mk.injEq] at he
      · rw [he.2.2]
      · exact (hn' v he.1).elim
      · exact (hn' u he.1.symm).elim
      · rw [show u = v from Subtype.ext (Prod.ext he.1 he.2.2),he.2.1]
    have hg := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hg
    have hl : (Y-1)*X ≤ Fintype.card U * X := Nat.mul_le_mul_right _ (hb i)
    rw [Nat.sub_mul,one_mul,mul_comm Y] at hl
    omega
  have low (i) : X*Y ≤ Fintype.card (T i) := by
    by_cases hm : ∃ x, mixed i x
    · obtain ⟨x,h⟩ := hm
      let f : Fin X × Fin Y → T i := fun q => ⟨(x,q),.inl h⟩
      have hi : Function.Injective f := fun a b e => congrArg (fun t : T i => t.val.2) e
      simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective _ hi
    exact (pure i hm).le
  have hm (i) : ∃ x, mixed i x := by
    by_contra hn
    have hg : (∑ _ : Fin w, X*Y) < ∑ j, Fintype.card (T j) :=
      Finset.sum_lt_sum (fun j _ => low j) ⟨i,Finset.mem_univ _,pure i hn⟩
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hg
    exact (not_lt_of_ge total) hg
  choose f hf using hm
  have hi : Function.Injective f := by
    intro i j e
    obtain ⟨r,h⟩ := (hf i).1
    obtain ⟨s,g⟩ := (hf j).2
    exact ab _ _ _ _ _ (e ▸ h) g
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hi,rfl⟩),hf⟩
end PolyBridge
#print axioms PolyBridge.shadows
