import Mathlib

open scoped BigOperators ENNReal

namespace PosetConvergence

/-- A finite poset represented on `Fin n` with a strict order relation `lt`. -/
structure FinPoset where
  n : ℕ
  lt : Fin n → Fin n → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ x y z, lt x y → lt y z → lt x z

namespace FinPoset

/-- Non-strict order associated to `lt`. -/
def le (P : FinPoset) (x y : Fin P.n) : Prop :=
  x = y ∨ P.lt x y

lemma asymm (P : FinPoset) {x y : Fin P.n} (hxy : P.lt x y) (hyx : P.lt y x) : False :=
  P.irrefl x (P.trans x y x hxy hyx)

/-- An order ideal (downset) of `P`. -/
def IsOrderIdeal (P : FinPoset) (I : Finset (Fin P.n)) : Prop :=
  ∀ x y : Fin P.n, P.lt x y → y ∈ I → x ∈ I

lemma isOrderIdeal_empty (P : FinPoset) : P.IsOrderIdeal ∅ := by
  intro x y _ hy; simp at hy

lemma isOrderIdeal_univ (P : FinPoset) : P.IsOrderIdeal Finset.univ := by
  intro x _ _ _; exact Finset.mem_univ x

/-- The subposet induced on a subset `S` of `P`. -/
noncomputable def subposet (P : FinPoset) (S : Finset (Fin P.n)) : FinPoset where
  n := S.card
  lt i j := P.lt (S.equivFin.symm i).val (S.equivFin.symm j).val
  irrefl i := P.irrefl _
  trans i j k := P.trans _ _ _

/-- The chain of length `k` (counting elements). -/
def chain (k : ℕ) : FinPoset where
  n := k
  lt i j := i < j
  irrefl _ := lt_irrefl _
  trans _ _ _ := lt_trans

/-- Every nonempty finite poset admits a linear extension `Fin P.n ≃ Fin P.n`
preserving `P.lt`. -/
lemma exists_linear_extension (P : FinPoset) :
    ∃ e : Fin P.n ≃ Fin P.n, ∀ x y, P.lt x y → e x < e y := by
  classical
  -- Induct on P.n by removing a minimal element at each step.
  letI : Preorder (Fin P.n) :=
    { le := P.le
      lt := P.lt
      le_refl := fun x => Or.inl rfl
      le_trans := fun x y z hxy hyz => by
        rcases hxy with rfl | hxy
        · exact hyz
        · rcases hyz with rfl | hyz
          · exact Or.inr hxy
          · exact Or.inr (P.trans x y z hxy hyz)
      lt_iff_le_not_ge := fun x y => by
        constructor
        · intro h
          refine ⟨Or.inr h, ?_⟩
          rintro (rfl | h')
          · exact P.irrefl _ h
          · exact P.asymm h h'
        · rintro ⟨rfl | h, hn⟩
          · exact (hn (Or.inl rfl)).elim
          · exact h }
  letI : PartialOrder (Fin P.n) :=
    { le_antisymm := fun x y hxy hyx => by
        rcases hxy with rfl | hxy
        · rfl
        · rcases hyx with rfl | hyx
          · rfl
          · exact (P.asymm hxy hyx).elim }
  let l := @Fintype.card (Fin P.n) _
  -- Build a bijection by sorting via height: max length of strictly descending chain ending at x.
  -- Or simpler: strong induction on `S : Finset (Fin P.n)`.
  have haux : ∀ S : Finset (Fin P.n),
      ∃ f : Fin S.card ≃ S, ∀ i j, P.lt (f i).val (f j).val → i < j := by
    intro S
    induction hcard : S.card generalizing S with
    | zero =>
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      refine ⟨{ toFun := fun i => Fin.elim0 i
                invFun := fun x => (Finset.notMem_empty x.val x.property).elim
                left_inv := fun i => Fin.elim0 i
                right_inv := fun x => (Finset.notMem_empty x.val x.property).elim }, ?_⟩
      intro i; exact Fin.elim0 i
    | succ k ih =>
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      -- Pick a P-minimal element of S directly (avoiding Fin's built-in PartialOrder).
      have hex_min : ∃ m ∈ S, ∀ x ∈ S, ¬ P.lt x m := by
        have hgo : ∀ (T : Finset (Fin P.n)), T.Nonempty → ∃ m ∈ T, ∀ x ∈ T, ¬ P.lt x m := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro h; exact (Finset.not_nonempty_empty h).elim
          | @insert a T _ ihT =>
            intro _
            by_cases hTe : T.Nonempty
            · obtain ⟨m, hmT, hm⟩ := ihT hTe
              by_cases ha : P.lt a m
              · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
                intro x hx hxa
                rcases Finset.mem_insert.mp hx with rfl | hxT
                · exact P.irrefl _ hxa
                · exact hm x hxT (P.trans x a m hxa ha)
              · refine ⟨m, Finset.mem_insert_of_mem hmT, ?_⟩
                intro x hx hxm
                rcases Finset.mem_insert.mp hx with rfl | hxT
                · exact ha hxm
                · exact hm x hxT hxm
            · rw [Finset.not_nonempty_iff_eq_empty] at hTe
              subst hTe
              refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
              intro x hx hxa
              rw [Finset.mem_singleton.mp hx] at hxa
              exact P.irrefl _ hxa
        exact hgo S hne
      obtain ⟨m, hmS, hmin⟩ := hex_min
      let S' := S.erase m
      have hcard' : S'.card = k := by
        rw [Finset.card_erase_of_mem hmS, hcard]
        rfl
      obtain ⟨f', hf'⟩ := ih S' hcard'
      let g : Fin (k + 1) → S := fun i =>
        if h : i.val = 0 then ⟨m, hmS⟩
        else
          let j : Fin k := ⟨i.val - 1, by omega⟩
          ⟨(f' j).val, Finset.mem_of_mem_erase (f' j).property⟩
      have hg_inj : Function.Injective g := by
        intro i j hij
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
        · ext; omega
        · exfalso
          simp only [g, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
          have hm' : m ∈ S' := by rw [hij]; exact (f' ⟨j.val - 1, by omega⟩).property
          exact Finset.notMem_erase m S hm'
        · exfalso
          simp only [g, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
          have hm' : m ∈ S' := by rw [← hij]; exact (f' ⟨i.val - 1, by omega⟩).property
          exact Finset.notMem_erase m S hm'
        · simp only [g, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
          have hsub : f' ⟨i.val - 1, by omega⟩ = f' ⟨j.val - 1, by omega⟩ :=
            Subtype.ext hij
          have hfin := f'.injective hsub
          ext
          have := congrArg Fin.val hfin
          dsimp at this
          omega
      have hcard_eq : Fintype.card (Fin (k + 1)) = Fintype.card S := by
        simp [hcard]
      let e : Fin (k + 1) ≃ S := Equiv.ofBijective g
        ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq⟩)
      refine ⟨e, ?_⟩
      intro i j hij
      change P.lt (g i).val (g j).val at hij
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · exfalso
        simp only [g, hi, hj, ↓reduceDIte] at hij
        exact P.irrefl m hij
      · exact Fin.mk_lt_mk.mpr (by omega)
      · exfalso
        simp only [g, hi, hj, ↓reduceDIte] at hij
        have hxS : (f' ⟨i.val - 1, by omega⟩).val ∈ S :=
          Finset.mem_of_mem_erase (f' ⟨i.val - 1, by omega⟩).property
        exact hmin _ hxS hij
      · simp only [g, hi, hj, ↓reduceDIte] at hij
        have := hf' ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ hij
        exact Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp this; omega)
  obtain ⟨f, hf⟩ := haux Finset.univ
  have hc : (Finset.univ : Finset (Fin P.n)).card = P.n := by simp
  let e1 : Fin P.n ≃ Fin (Finset.univ : Finset (Fin P.n)).card := finCongr hc.symm
  let e2 : (Finset.univ : Finset (Fin P.n)) ≃ Fin P.n :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := (e1.trans (f.trans e2)).symm
  refine ⟨e, ?_⟩
  intro x y hxy
  have h1 := hf (e1 (e x)) (e1 (e y))
  have hx : (f (e1 (e x))).val = x := by
    have := (e1.trans (f.trans e2)).apply_symm_apply x
    exact this
  have hy : (f (e1 (e y))).val = y := by
    have := (e1.trans (f.trans e2)).apply_symm_apply y
    exact this
  rw [hx, hy] at h1
  have := h1 hxy
  exact Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp this; exact this)

end FinPoset

/-- A weak copy of a poset `(α, lt)` inside a subset `S` of `(β, rel)`. -/
def HasWeakCopyRel {α β : Type*} (lt : α → α → Prop) (rel : β → β → Prop)
    (S : β → Prop) : Prop :=
  ∃ f : α → β, Function.Injective f ∧ (∀ x, S (f x)) ∧ (∀ x y, lt x y → rel (f x) (f y))

/-- A weak copy of `P : FinPoset` inside a family `F ⊆ B_n`. -/
def HasWeakCopy (P : FinPoset) {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∃ f : Fin P.n → Finset (Fin n),
    Function.Injective f ∧ (∀ x, f x ∈ F) ∧ (∀ x y, P.lt x y → f x ⊂ f y)

/-- `F` is weakly `P`-free. -/
def Avoids (P : FinPoset) {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ¬ HasWeakCopy P F

/-- `F` avoids weak copies of every poset in `Ps`. -/
def AvoidsList (Ps : List FinPoset) {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ P ∈ Ps, Avoids P F

lemma AvoidsList.mono {Ps Qs : List FinPoset} {n : ℕ} {F G : Finset (Finset (Fin n))}
    (hsub : ∀ P ∈ Ps, P ∈ Qs) (hFG : F ⊆ G) (h : AvoidsList Qs G) : AvoidsList Ps F := by
  intro P hP ⟨f, hinj, hmem, hlt⟩
  exact h P (hsub P hP) ⟨f, hinj, fun x => hFG (hmem x), hlt⟩

lemma avoids_empty (P : FinPoset) (hpos : 0 < P.n) {n : ℕ} :
    Avoids P (∅ : Finset (Finset (Fin n))) := by
  rintro ⟨f, _, hmem, _⟩
  exact Finset.notMem_empty _ (hmem ⟨0, hpos⟩)

lemma avoidsList_empty {Ps : List FinPoset} (hpos : ∀ P ∈ Ps, 0 < P.n) {n : ℕ} :
    AvoidsList Ps (∅ : Finset (Finset (Fin n))) :=
  fun P hP => avoids_empty P (hpos P hP)

/-- `La(n, Ps)`: maximum size of a `Ps`-free family of subsets of `Fin n`. -/
noncomputable def LaList (n : ℕ) (Ps : List FinPoset) : ℕ :=
  sSup {k : ℕ | ∃ F : Finset (Finset (Fin n)), AvoidsList Ps F ∧ F.card = k}

/-- `La(n, P)` for a single poset `P`. -/
noncomputable def La (n : ℕ) (P : FinPoset) : ℕ :=
  LaList n [P]

/-- Central binomial coefficient `b_n = C(n, ⌊n/2⌋)`. -/
def centralBinom (n : ℕ) : ℕ := Nat.choose n (n / 2)

/-- Lubell mass `ℓ_n(F) = ∑_{X ∈ F} C(n, |X|)⁻¹`. -/
noncomputable def lubellMass (n : ℕ) (F : Finset (Finset (Fin n))) : ℝ :=
  ∑ X ∈ F, ((Nat.choose n X.card : ℝ))⁻¹

lemma lubellMass_nonneg (n : ℕ) (F : Finset (Finset (Fin n))) :
    0 ≤ lubellMass n F := by
  apply Finset.sum_nonneg
  intro X _
  positivity

lemma lubellMass_empty (n : ℕ) : lubellMass n ∅ = 0 := by
  simp [lubellMass]

lemma lubellMass_mono {n : ℕ} {F G : Finset (Finset (Fin n))} (h : F ⊆ G) :
    lubellMass n F ≤ lubellMass n G := by
  apply Finset.sum_le_sum_of_subset_of_nonneg h
  intro X _ _
  positivity

/-- Maximum Lubell mass of a `Ps`-free family supported on ranks `[a, b]` in `B_n`. -/
noncomputable def maxLubellInInterval (n : ℕ) (Ps : List FinPoset) (a b : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ F : Finset (Finset (Fin n)),
    AvoidsList Ps F ∧ (∀ X ∈ F, a ≤ X.card ∧ X.card ≤ b) ∧ lubellMass n F = x}

lemma exists_maxLubellInInterval (n : ℕ) (Ps : List FinPoset) (hpos : ∀ P ∈ Ps, 0 < P.n) (a b : ℕ) :
    ∃ F : Finset (Finset (Fin n)),
      AvoidsList Ps F ∧ (∀ X ∈ F, a ≤ X.card ∧ X.card ≤ b) ∧
      lubellMass n F = maxLubellInInterval n Ps a b := by
  let S : Set ℝ := {x : ℝ | ∃ F : Finset (Finset (Fin n)),
    AvoidsList Ps F ∧ (∀ X ∈ F, a ≤ X.card ∧ X.card ≤ b) ∧ lubellMass n F = x}
  have hne : S.Nonempty := ⟨0, ∅, avoidsList_empty hpos, by simp, lubellMass_empty n⟩
  have hfin : S.Finite := by
    have : S ⊆ (fun F : Finset (Finset (Fin n)) => lubellMass n F) '' Set.univ := by
      rintro x ⟨F, _, _, rfl⟩
      exact ⟨F, Set.mem_univ F, rfl⟩
    exact (Set.toFinite _).subset this
  have hne_f : hfin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  have hmem_s : hfin.toFinset.max' hne_f ∈ S :=
    hfin.mem_toFinset.mp (Finset.max'_mem _ _)
  have heq_s : sSup S = hfin.toFinset.max' hne_f := by
    apply le_antisymm
    · exact csSup_le hne (fun x hx => Finset.le_max' _ _ (hfin.mem_toFinset.mpr hx))
    · exact le_csSup hfin.bddAbove hmem_s
  change ∃ F : Finset (Finset (Fin n)),
    AvoidsList Ps F ∧ (∀ X ∈ F, a ≤ X.card ∧ X.card ≤ b) ∧ lubellMass n F = sSup S
  rw [heq_s]
  exact hmem_s

lemma lubellMass_le_maxLubellInInterval {n : ℕ} {Ps : List FinPoset} {a b : ℕ}
    {F : Finset (Finset (Fin n))} (hF : AvoidsList Ps F)
    (hr : ∀ X ∈ F, a ≤ X.card ∧ X.card ≤ b) :
    lubellMass n F ≤ maxLubellInInterval n Ps a b := by
  let S : Set ℝ := {x : ℝ | ∃ F : Finset (Finset (Fin n)),
    AvoidsList Ps F ∧ (∀ X ∈ F, a ≤ X.card ∧ X.card ≤ b) ∧ lubellMass n F = x}
  have hfin : S.Finite := by
    have : S ⊆ (fun G : Finset (Finset (Fin n)) => lubellMass n G) '' Set.univ := by
      rintro x ⟨G, _, _, rfl⟩
      exact ⟨G, Set.mem_univ G, rfl⟩
    exact (Set.toFinite _).subset this
  exact le_csSup hfin.bddAbove ⟨F, hF, hr, rfl⟩

lemma maxLubellInInterval_nonneg (n : ℕ) (Ps : List FinPoset) (hpos : ∀ P ∈ Ps, 0 < P.n) (a b : ℕ) :
    0 ≤ maxLubellInInterval n Ps a b := by
  have := lubellMass_le_maxLubellInInterval (n := n) (Ps := Ps) (a := a) (b := b)
    (F := ∅) (avoidsList_empty hpos) (by simp)
  simpa [lubellMass_empty] using this

/-- LaList realizes its supremum. -/
lemma exists_LaList_maximizer (n : ℕ) (Ps : List FinPoset) (hpos : ∀ P ∈ Ps, 0 < P.n) :
    ∃ F : Finset (Finset (Fin n)), AvoidsList Ps F ∧ F.card = LaList n Ps := by
  let S : Set ℕ := {k : ℕ | ∃ F : Finset (Finset (Fin n)), AvoidsList Ps F ∧ F.card = k}
  have hne : S.Nonempty := ⟨0, ∅, avoidsList_empty hpos, Finset.card_empty⟩
  have hbdd : BddAbove S := by
    refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
    rintro k ⟨F, _, rfl⟩
    exact Finset.card_le_univ F
  exact Nat.sSup_mem hne hbdd

lemma card_le_LaList {n : ℕ} {Ps : List FinPoset} {F : Finset (Finset (Fin n))}
    (hF : AvoidsList Ps F) : F.card ≤ LaList n Ps := by
  refine le_csSup ?_ ⟨F, hF, rfl⟩
  refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
  rintro k ⟨G, _, rfl⟩
  exact Finset.card_le_univ G

/-- Strict product order on `B_d × ℤ`. -/
def prodLt {d : ℕ} (p q : Finset (Fin d) × ℤ) : Prop :=
  p.1 ⊆ q.1 ∧ p.2 ≤ q.2 ∧ p ≠ q

lemma prodLt_irrefl {d : ℕ} (p : Finset (Fin d) × ℤ) : ¬ prodLt p p := by
  rintro ⟨_, _, hne⟩; exact hne rfl

lemma prodLt_trans {d : ℕ} {p q r : Finset (Fin d) × ℤ}
    (hpq : prodLt p q) (hqr : prodLt q r) : prodLt p r := by
  refine ⟨hpq.1.trans hqr.1, hpq.2.1.trans hqr.2.1, ?_⟩
  intro heq
  apply hpq.2.2
  have h1 : p.1 = q.1 := Finset.Subset.antisymm hpq.1 (heq ▸ hqr.1)
  have h2 : p.2 = q.2 := le_antisymm hpq.2.1 (heq ▸ hqr.2.1)
  exact Prod.ext h1 h2

/-- A realization of a marked height in dimension `d` with mark bound `K`. -/
structure MarkedData (d K : ℕ) where
  h : Finset (Fin d) → ℤ
  h_empty : h ∅ = 0
  h_anti : ∀ x y : Finset (Fin d), x ⊆ y → h y ≤ h x
  M : Finset (Fin d) → Finset ℤ
  M_bound : ∀ x, ∀ s ∈ M x, |s| ≤ (K : ℤ)

/-- Marked points of a realization as a predicate on `B_d × ℤ`. -/
def MarkedData.points {d K : ℕ} (ω : MarkedData d K) : Finset (Fin d) × ℤ → Prop :=
  fun p => (p.2 - ω.h p.1) ∈ ω.M p.1

instance instCountableMarkedData (d K : ℕ) : Countable (MarkedData d K) := by
  let f : MarkedData d K → (Finset (Fin d) → ℤ) × (Finset (Fin d) → Finset ℤ) :=
    fun ω => (ω.h, ω.M)
  have hf : Function.Injective f := by
    intro a b hab
    cases a; cases b
    simp only [f, Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    rfl
  exact hf.countable

/-- Interface for an extracted system of marked heights needed by Section 2. -/
structure MarkedSystem where
  K : ℕ
  L : ℕ
  Qs : List FinPoset
  Qs_ne : Qs ≠ []
  Qs_pos : ∀ Q ∈ Qs, 0 < Q.n
  r : ℝ
  r_nonneg : 0 ≤ r
  lawA : PMF ℕ
  meanA_le_one : ∑' a : ℕ, (a : ℝ≥0∞) * lawA a ≤ 1
  law : ∀ m : ℕ, PMF (MarkedData m K)
  avoids_as : ∀ m ω, law m ω ≠ 0 →
    ∀ Q ∈ Qs, ¬ HasWeakCopyRel Q.lt prodLt ω.points
  card_M_le : ∀ m ω, law m ω ≠ 0 → ∀ x, (ω.M x).card ≤ L
  expected_marks : ∀ m (x : Finset (Fin m)),
    ∑' ω, (law m ω).toReal * ((ω.M x).card : ℝ) = r
  edge_law : ∀ m (x : Finset (Fin m)) (i : Fin m), i ∉ x →
    (law m).map (fun ω => (ω.h x - ω.h (insert i x)).toNat) = lawA

/-- Compatibility of `HasWeakCopy` with the original statement over any finite `PartialOrder`. -/
def HasWeakCopyOrder {α : Type*} [PartialOrder α] {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∃ f : α → Finset (Fin n),
    Function.Injective f ∧ (∀ x, f x ∈ F) ∧ (∀ x y, x < y → f x ⊂ f y)

/-- Convert any finite nonempty `PartialOrder` to a `FinPoset` with identical weak copies. -/
noncomputable def finPosetOfPartialOrder (α : Type*) [Fintype α] [PartialOrder α] : FinPoset where
  n := Fintype.card α
  lt i j := (Fintype.equivFin α).symm i < (Fintype.equivFin α).symm j
  irrefl _ := lt_irrefl _
  trans _ _ _ := lt_trans

lemma hasWeakCopy_iff_order (α : Type*) [Fintype α] [PartialOrder α] {n : ℕ}
    (F : Finset (Finset (Fin n))) :
    HasWeakCopy (finPosetOfPartialOrder α) F ↔ HasWeakCopyOrder (α := α) F := by
  let e := Fintype.equivFin α
  constructor
  · rintro ⟨f, hinj, hmem, hlt⟩
    refine ⟨f ∘ e, hinj.comp e.injective, fun x => hmem (e x), ?_⟩
    intro x y hxy
    apply hlt
    change e.symm (e x) < e.symm (e y)
    simpa using hxy
  · rintro ⟨f, hinj, hmem, hlt⟩
    refine ⟨f ∘ e.symm, hinj.comp e.symm.injective, fun i => hmem (e.symm i), ?_⟩
    intro i j hij
    exact hlt _ _ hij

/-- The exact transfer statement (1) from `input/submission.md`. -/
def TransferStatement (Ps : List FinPoset) : Prop :=
  ∀ (seq : ℕ → ℕ) (l u : ℕ → ℕ) (F : ∀ k, Finset (Finset (Fin (seq k)))) (lam : ℝ),
    Filter.Tendsto seq Filter.atTop Filter.atTop →
    Filter.Tendsto l Filter.atTop Filter.atTop →
    Filter.Tendsto (fun k => seq k - u k) Filter.atTop Filter.atTop →
    (∀ k, AvoidsList Ps (F k)) →
    (∀ k, ∀ X ∈ F k, l k ≤ X.card ∧ X.card ≤ u k) →
    Filter.Tendsto (fun k => lubellMass (seq k) (F k)) Filter.atTop (nhds lam) →
    ∀ (a b : ℕ → ℕ) (c₁ c₂ : ℝ),
      0 < c₁ → c₁ ≤ c₂ →
      (∀ᶠ m in Filter.atTop,
        a m ≤ b m ∧ b m ≤ m ∧
        c₁ * Real.sqrt m ≤ (b m - a m + 1 : ℝ) ∧
        (b m - a m + 1 : ℝ) ≤ c₂ * Real.sqrt m) →
      ∀ ε > 0, ∀ᶠ m in Filter.atTop,
        lam - ε ≤ maxLubellInInterval m Ps (a m) (b m)

end PosetConvergence
