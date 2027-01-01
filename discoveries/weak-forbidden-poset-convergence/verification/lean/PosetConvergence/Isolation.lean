import PosetConvergence.Defs

open scoped BigOperators

namespace PosetConvergence

/-! ## Pilot lemmas from `input/Isolation.lean` -/

/-- Number of entries strictly below a threshold among the first `n` entries. -/
def below (u : Nat → Int) (a : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => below u a n + if u n < a then 1 else 0

private theorem compareCounts (u v : Nat → Int) (a b : Int) (n : Nat)
    (sub : ∀ k < n, u k < a → v k < b) :
    below u a n ≤ below v b n ∧
    (∀ i < n, a ≤ u i → v i < b → below u a n < below v b n) := by
  induction n with
  | zero => simp [below]
  | succ n ih =>
    obtain ⟨weak, strict⟩ := ih (fun k hk => sub k (by omega))
    have last := sub n (by omega)
    simp only [below]
    constructor
    · split <;> split <;> omega
    · intro i hi hu hv
      by_cases e : i = n
      · subst i
        split <;> omega
      · have := strict i (by omega) hu hv
        split <;> split <;> omega

/-- Equal lower counts of isolated floored shifted heights force equal median index. -/
theorem sameIndex (u v : Nat → Int) (n i j : Nat) (K s t : Int)
    (hi : i < n) (_hj : j < n)
    (mono : ∀ k < n, v k ≤ u k)
    (low : -K ≤ s) (high : t ≤ K)
    (comp : u i + s ≤ v j + t)
    (isoU : ∀ k < n, k ≠ i → u k < u i - 2 * K ∨ u i + 2 * K < u k)
    (isoV : ∀ k < n, k ≠ j → v k < v j - 2 * K ∨ v j + 2 * K < v k)
    (_nonneg : 0 ≤ K)
    (rank : below u (u i) n = below v (v j) n) : i = j := by
  have sub : ∀ k < n, u k < u i → v k < v j := by
    intro k hk lt
    have ne : k ≠ i := by intro e; subst k; omega
    have := isoU k hk ne
    have le := mono k hk
    omega
  apply Classical.byContradiction
  intro ne
  have gap := isoV i hi ne
  have le := mono i hi
  have extra : v i < v j := by omega
  have strict := (compareCounts u v (u i) (v j) n sub).2 i hi (by omega) extra
  omega

/-- Connectivity in the undirected comparability graph. -/
inductive CompPath {α : Type*} (lt : α → α → Prop) (x : α) : α → Prop where
  | here : CompPath lt x x
  | step {y z} : CompPath lt x y → (lt y z ∨ lt z y) → CompPath lt x z

lemma compPath_symm {α : Type*} {lt : α → α → Prop} {x y : α}
    (h : CompPath lt x y) : CompPath lt y x := by
  induction h with
  | here => exact CompPath.here
  | step _ edge ih =>
    have single : ∀ {a b}, lt a b ∨ lt b a → CompPath lt b a := fun e =>
      CompPath.step CompPath.here e.symm
    have trans : ∀ {a b c}, CompPath lt a b → CompPath lt b c → CompPath lt a c := by
      intro a b c h1 h2
      induction h2 with
      | here => exact h1
      | step _ e ih2 => exact CompPath.step ih2 e
    exact trans (single edge) ih

lemma compPath_trans {α : Type*} {lt : α → α → Prop} {x y z : α}
    (h1 : CompPath lt x y) (h2 : CompPath lt y z) : CompPath lt x z := by
  induction h2 with
  | here => exact h1
  | step _ e ih => exact CompPath.step ih e

/-- If each fixed copy omits a connected pattern, then so does the union
whenever comparable retained points have equal indices. -/
theorem omitConnected {α β : Type*} (lt : α → α → Prop) (rel : β → β → Prop)
    (root : α) (connected : ∀ x, CompPath lt root x)
    (idx : β → Nat) (agree : ∀ x y, rel x y → idx x = idx y)
    (absent : ∀ i (f : α → β), (∀ x y, f x = f y → x = y) →
      (∀ x y, lt x y → rel (f x) (f y)) → (∀ x, idx (f x) = i) → False)
    (f : α → β) (inj : ∀ x y, f x = f y → x = y)
    (pres : ∀ x y, lt x y → rel (f x) (f y)) : False := by
  apply absent (idx (f root)) f inj pres
  intro x
  induction connected x with
  | here => rfl
  | step _ edge ih =>
    cases edge with
    | inl h => exact (agree _ _ (pres _ _ h)).symm.trans ih
    | inr h => exact (agree _ _ (pres _ _ h)).trans ih

/-! ## Real-to-integer isolation bridge -/

/-- A real separation strictly larger than `2K + 1` implies the integer gap of `sameIndex`. -/
lemma floor_isolation {a b : ℝ} {K : ℕ} (h : |a - b| > 2 * (K : ℝ) + 1) :
    ⌊a⌋ < ⌊b⌋ - 2 * (K : ℤ) ∨ ⌊b⌋ + 2 * (K : ℤ) < ⌊a⌋ := by
  rcases lt_abs.mp h with hpos | hneg
  · right
    have h1 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
    have h2 : a - 1 < (⌊a⌋ : ℝ) := Int.sub_one_lt_floor a
    have h3 : ((⌊b⌋ + 2 * (K : ℤ) : ℤ) : ℝ) < (⌊a⌋ : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  · left
    have h1 : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
    have h2 : b - 1 < (⌊b⌋ : ℝ) := Int.sub_one_lt_floor b
    have h3 : (⌊a⌋ : ℝ) < ((⌊b⌋ - 2 * (K : ℤ) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3

/-- Equal `below` count for a strict real median among `2k + 1` distinct numbers. -/
lemma below_floor_eq_of_isolated_median {N : ℕ} (h : Fin N → ℝ) (i : Fin N) (K : ℕ)
    (hbelow : (Finset.univ.filter (fun j => h j < h i)).card = N / 2)
    (hiso : ∀ j : Fin N, j ≠ i → |h j - h i| > 2 * (K : ℝ) + 1) :
    below (fun m => if hm : m < N then ⌊h ⟨m, hm⟩⌋ else 0) ⌊h i⌋ N = N / 2 := by
  have hbelow_eq : ∀ n ≤ N,
      below (fun m => if hm : m < N then ⌊h ⟨m, hm⟩⌋ else 0) ⌊h i⌋ n =
      ((Finset.range n).filter (fun m => if hm : m < N then ⌊h ⟨m, hm⟩⌋ < ⌊h i⌋ else False)).card := by
    intro n hn
    induction n with
    | zero => simp [below]
    | succ n ih =>
      simp only [below, ih (by omega), Finset.range_add_one, Finset.filter_insert]
      have hn' : n < N := by omega
      simp only [hn', ↓reduceDIte]
      by_cases hlt : ⌊h ⟨n, hn'⟩⌋ < ⌊h i⌋
      · simp [hlt, Finset.card_insert_of_notMem, Nat.add_comm]
      · simp [hlt]
  rw [hbelow_eq N le_rfl, ← hbelow]
  refine Finset.card_bij (fun m hm => ⟨m, Finset.mem_range.mp (Finset.mem_filter.mp hm).1⟩) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    have hm' : m < N := hm.1
    have hf : ⌊h ⟨m, hm'⟩⌋ < ⌊h i⌋ := by simpa [hm'] using hm.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    push_neg at hge
    by_cases heq : (⟨m, hm'⟩ : Fin N) = i
    · rw [heq] at hf; omega
    · rcases floor_isolation (hiso ⟨m, hm'⟩ heq) with hl | hr
      · have hle : ⌊h i⌋ ≤ ⌊h ⟨m, hm'⟩⌋ := Int.floor_mono hge
        omega
      · omega
  · intro m₁ _ m₂ _ heq
    exact congrArg Fin.val heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.val, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range, j.isLt, true_and, ↓reduceDIte]
    have hne : j ≠ i := fun heq => by rw [heq] at hj; exact lt_irrefl _ hj
    rcases floor_isolation (hiso j hne) with hl | hr
    · have hK : (0 : ℤ) ≤ K := Nat.cast_nonneg K; linarith
    · have hle : ⌊h j⌋ ≤ ⌊h i⌋ := Int.floor_mono hj.le
      have hK : (0 : ℤ) ≤ K := Nat.cast_nonneg K
      linarith

/-- Integer shift property for real floor of `h(x) + r` when `h(x) ∈ ℤ`. -/
lemma floor_int_add_real (z : ℤ) (r : ℝ) : ⌊(z : ℝ) + r⌋ = z + ⌊r⌋ :=
  Int.floor_intCast_add z r

/-! ## Greedy connected-component pruning -/

/-- A subset of `Q` closed under comparability paths (a union of connected components). -/
lemma exists_absent_component_pruning {β : Type*} [DecidableEq β] (Q : FinPoset) (hQ : 0 < Q.n)
    (rel : β → β → Prop) (S : Finset β)
    (hfree : ¬ HasWeakCopyRel Q.lt rel (fun x => x ∈ S)) :
    ∃ (C : Finset (Fin Q.n)) (D : Finset β),
      C.Nonempty ∧
      (∀ x ∈ C, ∀ y ∈ C, CompPath (fun a b => Q.lt a b) x y) ∧
      (∀ x ∈ C, ∀ y : Fin Q.n, CompPath Q.lt x y → y ∈ C) ∧
      D ⊆ S ∧
      D.card ≤ Q.n ∧
      ¬ HasWeakCopyRel (fun (a b : C) => Q.lt a.val b.val) rel (fun x => x ∈ S \ D) := by
  classical
  -- Partition `Fin Q.n` into connected components via `Setoid`.
  let eqv : Setoid (Fin Q.n) :=
    { r := CompPath Q.lt
      iseqv := ⟨fun _ => CompPath.here, fun h => compPath_symm h, fun h1 h2 => compPath_trans h1 h2⟩ }
  let comps : Finset (Finset (Fin Q.n)) :=
    Finset.univ.image (fun x : Fin Q.n => Finset.univ.filter (fun y => CompPath Q.lt x y))
  -- Greedy induction over any subcollection `cs ⊆ comps` of pairwise disjoint components.
  have hgreedy : ∀ (cs : Finset (Finset (Fin Q.n))) (D : Finset β),
      (∀ C ∈ cs, C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ C, CompPath Q.lt x y) →
      (∀ C₁ ∈ cs, ∀ C₂ ∈ cs, C₁ ≠ C₂ → Disjoint C₁ C₂) →
      (∀ C ∈ cs, ∀ x ∈ C, ∀ y : Fin Q.n, CompPath Q.lt x y → y ∈ C) →
      (∃ (C : Finset (Fin Q.n)) (D' : Finset β),
        C ∈ cs ∧ D ⊆ D' ∧ D' ⊆ S ∪ D ∧ (D' \ D).card ≤ (cs.biUnion id).card ∧
        ¬ HasWeakCopyRel (fun (a b : C) => Q.lt a.val b.val) rel (fun x => x ∈ S \ D')) ∨
      (∃ f : (cs.biUnion id) → β,
        Function.Injective f ∧ (∀ x, f x ∈ S \ D) ∧
        (∀ x y, Q.lt x.val y.val → rel (f x) (f y))) := by
    intro cs
    induction cs using Finset.induction_on with
    | empty =>
      intro D _ _ _
      right
      refine ⟨fun x => False.elim (by have := x.property; simp at this),
        fun x => False.elim (by have := x.property; simp at this),
        fun x => False.elim (by have := x.property; simp at this),
        fun x => False.elim (by have := x.property; simp at this)⟩
    | @insert C cs hnot ih =>
      intro D hcomp hdisj hclosed
      by_cases hex : HasWeakCopyRel (fun (a b : C) => Q.lt a.val b.val) rel (fun x => x ∈ S \ D)
      · obtain ⟨fC, hCinj, hCmem, hClt⟩ := hex
        let AC : Finset β := Finset.univ.image fC
        let D1 : Finset β := D ∪ AC
        have hAC_sub : AC ⊆ S \ D := by
          intro y hy
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
          exact hCmem x
        have hAC_card : AC.card ≤ C.card := by
          calc AC.card ≤ (Finset.univ : Finset C).card := Finset.card_image_le
            _ = C.card := by simp
        have hrec := ih D1
          (fun C' hC' => hcomp C' (Finset.mem_insert_of_mem hC'))
          (fun C₁ h₁ C₂ h₂ => hdisj C₁ (Finset.mem_insert_of_mem h₁) C₂ (Finset.mem_insert_of_mem h₂))
          (fun C' hC' => hclosed C' (Finset.mem_insert_of_mem hC'))
        rcases hrec with ⟨C', D', hC'mem, hD1D', hD'sub, hD'card, hC'abs⟩ | ⟨frest, hrinj, hrmem, hrlt⟩
        · left
          have hsub_u : D' ⊆ S ∪ D := by
            intro y hy
            rcases Finset.mem_union.mp (hD'sub hy) with h | h
            · exact Finset.mem_union_left D h
            · rcases Finset.mem_union.mp h with hD | hAC
              · exact Finset.mem_union_right S hD
              · exact Finset.mem_union_left D (Finset.mem_sdiff.mp (hAC_sub hAC)).1
          have hdiff_sub : D' \ D ⊆ (D' \ D1) ∪ AC := by
            intro y hy
            obtain ⟨hyD', hyD⟩ := Finset.mem_sdiff.mp hy
            by_cases h1 : y ∈ D1
            · rcases Finset.mem_union.mp h1 with h | h
              · exact (hyD h).elim
              · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyD', h1⟩)
          have hdisj_C : Disjoint C (cs.biUnion id) := by
            rw [Finset.disjoint_biUnion_right]
            intro C'' hC''
            exact hdisj C (Finset.mem_insert_self _ _) C'' (Finset.mem_insert_of_mem hC'')
              (fun heq => hnot (heq ▸ hC''))
          have hcard_bound : (D' \ D).card ≤ ((insert C cs).biUnion id).card := by
            calc (D' \ D).card
                ≤ ((D' \ D1) ∪ AC).card := Finset.card_le_card hdiff_sub
              _ ≤ (D' \ D1).card + AC.card := Finset.card_union_le _ _
              _ ≤ (cs.biUnion id).card + C.card := add_le_add hD'card hAC_card
              _ = C.card + (cs.biUnion id).card := add_comm _ _
              _ = (C ∪ cs.biUnion id).card := (Finset.card_union_of_disjoint hdisj_C).symm
              _ = ((insert C cs).biUnion id).card := by simp [Finset.biUnion_insert]
          exact ⟨C', D', Finset.mem_insert_of_mem hC'mem,
            Finset.subset_union_left.trans hD1D', hsub_u, hcard_bound, hC'abs⟩
        · right
          let f : ((insert C cs).biUnion id) → β := fun x =>
            if hx : x.val ∈ C then fC ⟨x.val, hx⟩
            else frest ⟨x.val, by
              have hmem := Finset.mem_biUnion.mp x.property
              rcases hmem with ⟨C', hC', hxC'⟩
              rcases Finset.mem_insert.mp hC' with rfl | hC'cs
              · exact (hx hxC').elim
              · exact Finset.mem_biUnion.mpr ⟨C', hC'cs, hxC'⟩⟩
          have hf_mem : ∀ x, f x ∈ S \ D := by
            intro x
            by_cases hx : x.val ∈ C
            · simp only [f, hx, ↓reduceDIte]
              exact hCmem ⟨x.val, hx⟩
            · simp only [f, hx, ↓reduceDIte]
              have hm := hrmem ⟨x.val, by
                rcases Finset.mem_biUnion.mp x.property with ⟨C', hC', hxC'⟩
                rcases Finset.mem_insert.mp hC' with rfl | hC'cs
                · exact (hx hxC').elim
                · exact Finset.mem_biUnion.mpr ⟨C', hC'cs, hxC'⟩⟩
              exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hm).1,
                fun hD => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_left AC hD)⟩
          have hf_inj : Function.Injective f := by
            intro x y hxy
            by_cases hx : x.val ∈ C <;> by_cases hy : y.val ∈ C
            · simp only [f, hx, hy, ↓reduceDIte] at hxy
              have hval : (⟨x.val, hx⟩ : C) = ⟨y.val, hy⟩ := hCinj hxy
              exact Subtype.ext (congrArg (fun z : C => z.val) hval)
            · exfalso
              simp only [f, hx, hy, ↓reduceDIte] at hxy
              have hm := hrmem ⟨y.val, by
                rcases Finset.mem_biUnion.mp y.property with ⟨C', hC', hyC'⟩
                rcases Finset.mem_insert.mp hC' with rfl | hC'cs
                · exact (hy hyC').elim
                · exact Finset.mem_biUnion.mpr ⟨C', hC'cs, hyC'⟩⟩
              have hnotAC : fC ⟨x.val, hx⟩ ∉ D1 := by
                rw [hxy]; exact (Finset.mem_sdiff.mp hm).2
              exact hnotAC (Finset.mem_union_right D (Finset.mem_image_of_mem fC (Finset.mem_univ _)))
            · exfalso
              simp only [f, hx, hy, ↓reduceDIte] at hxy
              have hm := hrmem ⟨x.val, by
                rcases Finset.mem_biUnion.mp x.property with ⟨C', hC', hxC'⟩
                rcases Finset.mem_insert.mp hC' with rfl | hC'cs
                · exact (hx hxC').elim
                · exact Finset.mem_biUnion.mpr ⟨C', hC'cs, hxC'⟩⟩
              have hnotAC : fC ⟨y.val, hy⟩ ∉ D1 := by
                rw [← hxy]; exact (Finset.mem_sdiff.mp hm).2
              exact hnotAC (Finset.mem_union_right D (Finset.mem_image_of_mem fC (Finset.mem_univ _)))
            · simp only [f, hx, hy, ↓reduceDIte] at hxy
              have hval := hrinj hxy
              exact Subtype.ext (congrArg (fun z : (cs.biUnion id) => z.val) hval)
          have hf_lt : ∀ x y, Q.lt x.val y.val → rel (f x) (f y) := by
            intro x y hxy
            by_cases hx : x.val ∈ C
            · have hy : y.val ∈ C :=
                hclosed C (Finset.mem_insert_self _ _) x.val hx y.val (CompPath.step CompPath.here (Or.inl hxy))
              simp only [f, hx, hy, ↓reduceDIte]
              exact hClt ⟨x.val, hx⟩ ⟨y.val, hy⟩ hxy
            · have hy : y.val ∉ C := fun hyC =>
                hx (hclosed C (Finset.mem_insert_self _ _) y.val hyC x.val (CompPath.step CompPath.here (Or.inr hxy)))
              simp only [f, hx, hy, ↓reduceDIte]
              exact hrlt _ _ hxy
          exact ⟨f, hf_inj, hf_mem, hf_lt⟩
      · left
        refine ⟨C, D, Finset.mem_insert_self _ _, Finset.Subset.rfl, Finset.subset_union_right, ?_, hex⟩
        simp
  have hcomp_ok : ∀ C ∈ comps, C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ C, CompPath Q.lt x y := by
    intro C hC
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hC
    refine ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, CompPath.here⟩⟩, ?_⟩
    intro x hx y hy
    exact compPath_trans (compPath_symm (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hy).2
  have hdisj_ok : ∀ C₁ ∈ comps, ∀ C₂ ∈ comps, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ h₁ C₂ h₂ hne
    obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨z₂, _, rfl⟩ := Finset.mem_image.mp h₂
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hz : CompPath Q.lt z₁ z₂ :=
      compPath_trans (Finset.mem_filter.mp hx₁).2 (compPath_symm (Finset.mem_filter.mp hx₂).2)
    exact ⟨fun hy => compPath_trans (compPath_symm hz) hy, fun hy => compPath_trans hz hy⟩
  have hclosed_ok : ∀ C ∈ comps, ∀ x ∈ C, ∀ y : Fin Q.n, CompPath Q.lt x y → y ∈ C := by
    intro C hC x hx y hxy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,
      compPath_trans (Finset.mem_filter.mp hx).2 hxy⟩
  have hunion_eq : comps.biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨Finset.univ.filter (fun y => CompPath Q.lt x y),
      Finset.mem_image_of_mem _ (Finset.mem_univ x),
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, CompPath.here⟩⟩
  rcases hgreedy comps ∅ hcomp_ok hdisj_ok hclosed_ok with
    ⟨C, D, hCmem, _, hDsub, hDcard, hCabs⟩ | ⟨f, hfinj, hfmem, hflt⟩
  · obtain ⟨hne, hconn⟩ := hcomp_ok C hCmem
    refine ⟨C, D, hne, hconn, hclosed_ok C hCmem, by simpa using hDsub, ?_, hCabs⟩
    simpa [hunion_eq] using hDcard
  · exfalso
    apply hfree
    refine ⟨fun x => f ⟨x, hunion_eq ▸ Finset.mem_univ x⟩, ?_, ?_, ?_⟩
    · intro x y hxy
      exact congrArg Subtype.val (hfinj hxy)
    · intro x
      simpa using hfmem ⟨x, hunion_eq ▸ Finset.mem_univ x⟩
    · intro x y hxy
      exact hflt _ _ hxy

/-- Prune a finite set `S` of marked points simultaneously for all `Q ∈ Qs`,
deleting at most `∑_{Q ∈ Qs} Q.n` points and recording an absent connected component
for every `Q ∈ Qs`. -/
lemma prune_list_components {β : Type*} [DecidableEq β] (Qs : List FinPoset) (hpos : ∀ Q ∈ Qs, 0 < Q.n)
    (rel : β → β → Prop) (S : Finset β)
    (hfree : ∀ Q ∈ Qs, ¬ HasWeakCopyRel Q.lt rel (fun x => x ∈ S)) :
    ∃ (S' : Finset β) (comp : ∀ Q ∈ Qs, Finset (Fin Q.n)),
      S' ⊆ S ∧
      (S \ S').card ≤ (Qs.map FinPoset.n).sum ∧
      (∀ Q hQ, (comp Q hQ).Nonempty) ∧
      (∀ Q hQ, ∀ x ∈ comp Q hQ, ∀ y ∈ comp Q hQ, CompPath Q.lt x y) ∧
      (∀ Q hQ, ∀ x ∈ comp Q hQ, ∀ y : Fin Q.n, CompPath Q.lt x y → y ∈ comp Q hQ) ∧
      (∀ Q hQ, ¬ HasWeakCopyRel (fun (a b : comp Q hQ) => Q.lt a.val b.val) rel (fun x => x ∈ S')) := by
  classical
  induction Qs generalizing S with
  | nil =>
    exact ⟨S, fun _ h => (List.not_mem_nil h).elim, Finset.Subset.rfl, by simp,
      fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim⟩
  | cons Q rest ih =>
    have hQpos : 0 < Q.n := hpos Q (by simp)
    have hQfree : ¬ HasWeakCopyRel Q.lt rel (fun x => x ∈ S) := hfree Q (by simp)
    obtain ⟨C, D, hCne, hCconn, hCclosed, hDS, hDcard, hCabs⟩ :=
      exists_absent_component_pruning Q hQpos rel S hQfree
    let S1 := S \ D
    have hrest_free : ∀ Q' ∈ rest, ¬ HasWeakCopyRel Q'.lt rel (fun x => x ∈ S1) := by
      intro Q' hQ' ⟨f, hinj, hmem, hlt⟩
      exact hfree Q' (List.mem_cons_of_mem Q hQ')
        ⟨f, hinj, fun x => (Finset.mem_sdiff.mp (hmem x)).1, hlt⟩
    obtain ⟨S', comp', hS'S1, hS'card, hne', hconn', hclosed', habs'⟩ :=
      ih (fun Q' hQ' => hpos Q' (List.mem_cons_of_mem Q hQ')) S1 hrest_free
    have hS'S : S' ⊆ S := hS'S1.trans Finset.sdiff_subset
    have hdiff_sub : S \ S' ⊆ D ∪ (S1 \ S') := by
      intro x hx
      obtain ⟨hxS, hxS'⟩ := Finset.mem_sdiff.mp hx
      by_cases hxD : x ∈ D
      · exact Finset.mem_union_left _ hxD
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, hxD⟩, hxS'⟩)
    refine ⟨S', fun Q' hQ' => if heq : Q' = Q then heq ▸ C else comp' Q' (by
        rcases List.mem_cons.mp hQ' with rfl | h
        · exact (heq rfl).elim
        · exact h), hS'S, ?_, ?_, ?_, ?_, ?_⟩
    · calc (S \ S').card
          ≤ (D ∪ (S1 \ S')).card := Finset.card_le_card hdiff_sub
        _ ≤ D.card + (S1 \ S').card := Finset.card_union_le _ _
        _ ≤ Q.n + (rest.map FinPoset.n).sum := add_le_add hDcard hS'card
        _ = ((Q :: rest).map FinPoset.n).sum := by simp
    · intro Q' hQ'
      by_cases heq : Q' = Q
      · subst Q'; simpa using hCne
      · simp only [heq, ↓reduceDIte]
        exact hne' Q' _
    · intro Q' hQ'
      by_cases heq : Q' = Q
      · subst Q'; simpa using hCconn
      · simp only [heq, ↓reduceDIte]
        exact hconn' Q' _
    · intro Q' hQ'
      by_cases heq : Q' = Q
      · subst Q'; simpa using hCclosed
      · simp only [heq, ↓reduceDIte]
        exact hclosed' Q' _
    · intro Q' hQ'
      by_cases heq : Q' = Q
      · subst Q'
        rintro ⟨f, hinj, hmem, hlt⟩
        refine hCabs ⟨fun x => f ⟨x.val, by simpa using x.property⟩, ?_, ?_, ?_⟩
        · intro x y hxy
          exact Subtype.ext (congrArg (fun z : {a // a ∈ (if heq : Q = Q then heq ▸ C else comp' Q _)} => z.val) (hinj hxy))
        · intro x; exact hS'S1 (hmem ⟨x.val, by simpa using x.property⟩)
        · intro x y hxy; exact hlt _ _ hxy
      · rintro ⟨f, hinj, hmem, hlt⟩
        have hmem_r : Q' ∈ rest := by
          rcases List.mem_cons.mp hQ' with rfl | h
          · exact (heq rfl).elim
          · exact h
        refine habs' Q' hmem_r ⟨fun x => f ⟨x.val, by simp [heq, x.property]⟩, ?_, ?_, ?_⟩
        · intro x y hxy
          have hxy' := hinj hxy
          exact Subtype.ext (congrArg (fun z : {a // a ∈ (if heq : Q' = Q then heq ▸ C else comp' Q' _)} => z.val) hxy')
        · intro x; exact hmem ⟨x.val, by simp [heq, x.property]⟩
        · intro x y hxy; exact hlt _ _ hxy

/-! ## Ideal-prefix concatenation property (4) -/

/-- The family of forbidden transition posets `P[J \ I]` for ideals `I ⊆ J` of `P`
with `I ∈ S` and `J ∉ T`. -/
def avoidsTransition (P : FinPoset) (S T : Finset (Finset (Fin P.n))) {n : ℕ}
    (G : Finset (Finset (Fin n))) : Prop :=
  ∀ (I J : Finset (Fin P.n)),
    P.IsOrderIdeal I → P.IsOrderIdeal J → I ⊆ J → I ∈ S → J ∉ T →
    ¬ HasWeakCopyRel (fun (a b : (J \ I : Finset (Fin P.n))) => P.lt a.val b.val)
        (fun X Y => X ⊂ Y) (fun X => X ∈ G)

/-- Core concatenation lemma (equation (4) of `input/submission.md`):
if families `G_0, ..., G_{s-1}` satisfy `avoidsTransition P (S j) (S (j+1)) (G j)`,
no strict comparison runs backwards between them, `∅ ∈ S 0`, and `univ ∉ S s`,
then their union avoids `P`. -/
theorem avoids_of_concat_transitions (P : FinPoset) (s : ℕ)
    (S : Fin (s + 1) → Finset (Finset (Fin P.n)))
    (G : Fin s → Finset (Finset (Fin n)))
    (h0 : (∅ : Finset (Fin P.n)) ∈ S 0)
    (hs : (Finset.univ : Finset (Fin P.n)) ∉ S ⟨s, Nat.lt_succ_self s⟩)
    (hdisj : ∀ i j : Fin s, i ≠ j → Disjoint (G i) (G j))
    (hforward : ∀ (i j : Fin s) (X Y : Finset (Fin n)),
      X ∈ G i → Y ∈ G j → X ⊂ Y → i ≤ j)
    (htrans : ∀ j : Fin s,
      avoidsTransition P (S j.castSucc) (S j.succ) (G j)) :
    Avoids P (Finset.univ.biUnion G) := by
  classical
  rintro ⟨f, hfinj, hfmem, hflt⟩
  -- For each k ≤ s, let I_k be the elements of P mapped into G_j for some j < k.
  let I : ℕ → Finset (Fin P.n) := fun k =>
    Finset.univ.filter (fun x => ∃ j : Fin s, j.val < k ∧ f x ∈ G j)
  have hI_ideal : ∀ k, P.IsOrderIdeal (I k) := by
    intro k x y hxy hy
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨j, hjk, hyj⟩ := hy
    obtain ⟨i, hxi⟩ := Finset.mem_biUnion.mp (hfmem x)
    have hle : i ≤ j := hforward i j (f x) (f y) hxi.2 hyj (hflt x y hxy)
    exact ⟨i, lt_of_le_of_lt hle hjk, hxi.2⟩
  have hI_mem : ∀ (k : ℕ) (hk : k ≤ s), I k ∈ S ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      have : I 0 = ∅ := by
        ext x; simp [I]
      rw [this]
      exact h0
    | succ k ih =>
      intro hk
      have hprev : I k ∈ S ⟨k, Nat.lt_succ_of_le (by omega)⟩ := ih (by omega)
      have hsub : I k ⊆ I (k + 1) := by
        intro x hx
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        obtain ⟨j, hjk, hxj⟩ := hx
        exact ⟨j, by omega, hxj⟩
      by_contra hnot
      have hbad := htrans ⟨k, by omega⟩ (I k) (I (k + 1))
        (hI_ideal k) (hI_ideal (k + 1)) hsub hprev hnot
      apply hbad
      refine ⟨fun x => f x.val, fun x y h => Subtype.ext (hfinj h), ?_, fun x y h => hflt _ _ h⟩
      intro x
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp x.property
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      obtain ⟨j, hjk, hxj⟩ := hx1
      have hjeq : j = ⟨k, by omega⟩ := by
        by_contra hne
        have hlt : j.val < k := by
          have hv : j.val ≠ k := fun h => hne (Fin.ext h)
          omega
        exact hx2 ⟨j, hlt, hxj⟩
      rwa [← hjeq]
  have hIs : I s = Finset.univ := by
    ext x
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (hfmem x)
    exact ⟨j, j.isLt, hxj⟩
  have hcontr := hI_mem s le_rfl
  rw [hIs] at hcontr
  exact hs hcontr

/-- A `FinPoset` list of all transition posets `P[J \ I]` for a given `Ps, S, T`. -/
noncomputable def transitionList (Ps : List FinPoset)
    (S T : ∀ P : FinPoset, Finset (Finset (Fin P.n))) : List FinPoset :=
  Ps.flatMap (fun P =>
    ((Finset.univ : Finset (Finset (Fin P.n))).product
      (Finset.univ : Finset (Finset (Fin P.n)))).toList.filterMap (fun p =>
      letI := Classical.propDecidable
      if P.IsOrderIdeal p.1 ∧ P.IsOrderIdeal p.2 ∧ p.1 ⊆ p.2 ∧ p.1 ∈ S P ∧ p.2 ∉ T P then
        some (P.subposet (p.2 \ p.1))
      else none))

lemma mem_transitionList_iff (Ps : List FinPoset)
    (S T : ∀ P : FinPoset, Finset (Finset (Fin P.n))) (Q : FinPoset) :
    Q ∈ transitionList Ps S T ↔
      ∃ P ∈ Ps, ∃ I J : Finset (Fin P.n),
        P.IsOrderIdeal I ∧ P.IsOrderIdeal J ∧ I ⊆ J ∧ I ∈ S P ∧ J ∉ T P ∧
        Q = P.subposet (J \ I) := by
  classical
  simp only [transitionList, List.mem_flatMap, List.mem_filterMap, Finset.mem_toList]
  constructor
  · rintro ⟨P, hP, ⟨I, J⟩, _, hsome⟩
    split at hsome
    · rename_i hcond
      injection hsome with heq
      refine ⟨P, hP, I, J, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, ?_⟩
      exact heq.symm.trans (by congr 1; ext x; simp)
    · cases hsome
  · rintro ⟨P, hP, I, J, hI, hJ, hsub, hIS, hJT, rfl⟩
    refine ⟨P, hP, (I, J), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    split
    · congr 2; ext x; simp
    · rename_i hneg
      exact (hneg ⟨hI, hJ, hsub, hIS, hJT⟩).elim

lemma transitionList_pos (Ps : List FinPoset)
    (S T : ∀ P : FinPoset, Finset (Finset (Fin P.n)))
    (hST : ∀ P ∈ Ps, ∀ I ∈ S P, I ∈ T P) :
    ∀ Q ∈ transitionList Ps S T, 0 < Q.n := by
  intro Q hQ
  obtain ⟨P, hP, I, J, _, _, hsub, hIS, hJT, rfl⟩ := (mem_transitionList_iff Ps S T Q).mp hQ
  have hne : I ≠ J := fun heq => hJT (heq ▸ hST P hP I hIS)
  have hss : I ⊂ J := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  have hcard : 0 < (J \ I).card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr (not_subset_of_ssubset hss))
  simpa [FinPoset.subposet] using hcard

lemma transitionList_ne (Ps : List FinPoset) (hPs : Ps ≠ [])
    (S T : ∀ P : FinPoset, Finset (Finset (Fin P.n)))
    (h0 : ∀ P ∈ Ps, (∅ : Finset (Fin P.n)) ∈ S P)
    (huniv : ∀ P ∈ Ps, (Finset.univ : Finset (Fin P.n)) ∉ T P) :
    transitionList Ps S T ≠ [] := by
  rcases List.exists_mem_of_ne_nil Ps hPs with ⟨P, hP⟩
  have hmem : P.subposet (Finset.univ \ ∅) ∈ transitionList Ps S T :=
    (mem_transitionList_iff Ps S T _).mpr
      ⟨P, hP, ∅, Finset.univ, P.isOrderIdeal_empty, P.isOrderIdeal_univ,
        Finset.empty_subset _, h0 P hP, huniv P hP, rfl⟩
  intro hempty
  rw [hempty] at hmem
  exact List.not_mem_nil hmem

lemma avoidsTransition_of_avoidsList (Ps : List FinPoset)
    (S T : ∀ P : FinPoset, Finset (Finset (Fin P.n))) {n : ℕ}
    (G : Finset (Finset (Fin n)))
    (hG : AvoidsList (transitionList Ps S T) G) :
    ∀ P ∈ Ps, avoidsTransition P (S P) (T P) G := by
  intro P hP I J hI hJ hsub hIS hJT ⟨f, hfinj, hfmem, hflt⟩
  have hQmem : P.subposet (J \ I) ∈ transitionList Ps S T :=
    (mem_transitionList_iff Ps S T _).mpr ⟨P, hP, I, J, hI, hJ, hsub, hIS, hJT, rfl⟩
  apply hG _ hQmem
  let e := (J \ I).equivFin
  refine ⟨fun i => f (e.symm i), hfinj.comp e.symm.injective, fun i => hfmem _, ?_⟩
  intro i j hij
  exact hflt _ _ hij

end PosetConvergence
