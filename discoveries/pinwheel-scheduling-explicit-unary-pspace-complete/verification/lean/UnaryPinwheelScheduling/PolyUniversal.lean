import UnaryPinwheelScheduling.PolyNames
noncomputable section
namespace PolyBridge.Free.Solid
open UnaryPinwheel Win
open scoped Classical
set_option maxHeartbeats 1000000
variable {c : PrescribedCalendar} (S : Solid c)
def base (c : PrescribedCalendar) := XY c * Lcm c
lemma divides {m : ℕ} (hp : 0 < m) (hb : m ≤ cap c) : m ∣ Lcm c :=
  Finset.dvd_prod_of_mem (fun x => x) (Finset.mem_Icc.mpr ⟨hp,hb⟩)
lemma small (j : App c) : span (.inl j) ∣ base c :=
  Nat.mul_dvd_mul_left _ (divides ((daily c).hb _) (cap_b c j.val))
lemma large (i : Hard c) : per i ∣ P c i.1 * base c := by
  obtain ⟨x,z,l⟩ := i
  change len l ∣ P c x * (XY c * Lcm c)
  rw [←mul_assoc]
  rcases l with j|b|⟨r,u⟩
  · exact (Nat.mul_dvd_mul_left _ (axis_dvd z)).trans (dvd_mul_right ..)
  · exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (axis_dvd z))
      (divides ((daily c).hb _) (cap_b c b.val.val))
  · exact Nat.mul_dvd_mul_left _ (divides (stride_pos _) (cap_f c u.val))

lemma pbase (x : Name c) : (P c x).Coprime (base c) := by
  apply (pc x).mul_right
  have aux (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 (cap c)) :
      (P c x).Coprime (∏ m ∈ s,m) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      obtain ⟨hp,hb⟩ := Finset.mem_Icc.mp (hs (Finset.mem_insert_self ..))
      exact (priv_small x hp hb).mul_right (ih ((Finset.subset_insert ..).trans hs))
  exact aux _ (Finset.Subset.refl _)

lemma simultaneous (r : Name c → ℤ) (t : ℤ) :
    ∃ v : ℤ, v ≡ t [ZMOD (base c:ℤ)] ∧ ∀ x, v ≡ r x [ZMOD (P c x:ℤ)] := by
  let m : Option (Name c) → ℕ := fun i => Option.elim i (base c) (P c)
  let u : Option (Name c) → ℤ := fun i => Option.elim i t r
  have hp : ∀ i ∈ Finset.univ, 0 < m i := by
    rintro (_|x) _
    · exact Nat.mul_pos (bigpos c) (lpos c)
    · exact (pp c x).pos
  have hc : ((Finset.univ : Finset (Option (Name c))) : Set (Option (Name c))).Pairwise (fun i j => (m i).Coprime (m j)) := by
    rintro (_|x) _ (_|y) _ hn
    · exact (hn rfl).elim
    · exact (pbase y).symm
    · exact pbase x
    · exact ppair (fun h => hn (congrArg some h))
  obtain ⟨v,hv⟩ := crt_list_int Finset.univ m u hp hc
  exact ⟨v,hv none (Finset.mem_univ _),fun x => hv (some x) (Finset.mem_univ _)⟩

def denied (f : Name c ≃ Name c) (t : ℤ) (x : Name c) :=
  ∃ (u : ℤ) (i : Hard c), i.1 = x ∧ S.column i = f x ∧ u ≡ t [ZMOD (base c:ℤ)] ∧
    u ≡ S.θ i [ZMOD (per i:ℤ)]
def apps (t : ℤ) (j : App c) := t ≡ S.phase (.inl j) [ZMOD (span (.inl j):ℤ)]

lemma worst (f : Name c ≃ Name c) (t : ℤ) :
    ∃ v : ℤ, v ≡ t [ZMOD (base c:ℤ)] ∧
      ∀ x, S.denied f t x → ∃ i : Hard c, S.column i = f x ∧ v ≡ S.θ i [ZMOD (per i:ℤ)] := by
  have aux (x) : ∃ u : ℤ, S.denied f t x → ∃ i : Hard c, i.1 = x ∧ S.column i = f x ∧
      u ≡ t [ZMOD (base c:ℤ)] ∧ u ≡ S.θ i [ZMOD (per i:ℤ)] := by
    by_cases h : S.denied f t x
    · obtain ⟨u,hu⟩ := h;exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun g => (h g).elim⟩
  choose r hr using aux
  obtain ⟨v,hv,hx⟩ := simultaneous r t
  refine ⟨v,hv,?_⟩
  intro x h
  obtain ⟨i,rfl,hi,hu,hd⟩ := hr x h
  exact ⟨i,hi,(Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (large i))
    ((mod_prod (pbase i.1) _ _).2 ⟨hx _,hv.trans hu.symm⟩)).trans hd⟩

theorem capacity (f : Name c ≃ Name c) (t : ℤ) :
    Fintype.card {j // S.apps t j} ≤ Fintype.card {x // ¬ S.denied f t x} := by
  obtain ⟨v,hv,hw⟩ := S.worst f t
  have due (j : {j // S.apps t j}) : S.apps v j.val :=
    (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (small j.val)) hv).trans j.2
  let g : {j // S.apps t j} → {x // ¬ S.denied f t x} := fun j =>
    ⟨f.symm (S.app j.val v),by
      intro hn
      obtain ⟨i,hi,h⟩ := hw _ hn
      rw [Equiv.apply_symm_apply] at hi
      cases S.inj v (.inr i) (.inl j.val) h (due j) hi⟩
  apply Fintype.card_le_of_injective g
  intro i j he
  exact Subtype.ext (Sum.inl.inj (S.inj v (.inl i.val) (.inl j.val) (due i) (due j)
    (f.symm.injective (congrArg Subtype.val he))))
end PolyBridge.Free.Solid
#print axioms PolyBridge.Free.Solid.capacity
