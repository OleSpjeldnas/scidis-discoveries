import Mathlib.Combinatorics.Hall.Basic
import OrdinalMMS5.Defs

namespace OrdinalMMS5

open Finset BigOperators

/-! ## Envy-Free Matching via Hall's Marriage Theorem -/

/-- **Envy-Free Matching Lemma**:
    Given a nonempty finite set of agents `A`, a finite set of bundles `B`,
    a bipartite acceptability relation `acc : α → β → Prop` (decidable),
    and a divider `div ∈ A` who accepts every bundle in `B`, with `|A| ≤ |B|`:
    there exists a nonempty subset `S ⊆ A` (containing `div`) and an injection `f : S → B`
    such that:
    1. Every `a ∈ S` accepts `f a`, and
    2. No remaining agent `a ∈ A \ S` accepts any matched bundle `f b` (`b ∈ S`). -/
theorem envy_free_matching {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (acc : α → β → Prop) [DecidableRel acc]
    (div : α) (hdivA : div ∈ A) (hdiv_all : ∀ b ∈ B, acc div b)
    (hcard : A.card ≤ B.card) :
    ∃ (S : Finset α) (f : α → β),
      S ⊆ A ∧ div ∈ S ∧
      Set.InjOn f (S : Set α) ∧
      (∀ a ∈ S, f a ∈ B ∧ acc a (f a)) ∧
      (∀ a ∈ A \ S, ∀ a' ∈ S, ¬ acc a (f a')) := by
  -- Neighborhood of a subset `Z ⊆ A` in `B`.
  let N : Finset α → Finset β := fun Z => B.filter (fun b => ∃ a ∈ Z, acc a b)
  -- Deficit function `def(Z) = |Z| - |N(Z)|` in `ℤ`.
  let deficit : Finset α → ℤ := fun Z => (Z.card : ℤ) - (N Z).card
  -- Choose `Z0 ⊆ A` maximizing `deficit` over `A.powerset` (with `div ∉ Z0`).
  -- Specifically, maximize over `P = A.powerset.filter (fun Z => div ∉ Z)`!
  -- Wait: `∅ ∈ P`, so `P` is nonempty!
  let P : Finset (Finset α) := A.powerset.filter (fun Z => div ∉ Z)
  have hPne : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨Z0, hZ0P, hZ0max⟩ := Finset.exists_max_image P deficit hPne
  have hZ0sub : Z0 ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hZ0P).1
  have hdiv_not : div ∉ Z0 := (Finset.mem_filter.mp hZ0P).2
  -- Also note: `deficit Z0 ≥ deficit ∅ = 0`, so `|N Z0| ≤ |Z0|`.
  have hdef0 : 0 ≤ deficit Z0 := by
    have := hZ0max ∅ (by simp [P])
    simpa [deficit, N] using this
  let S : Finset α := A \ Z0
  let T : Finset β := B \ N Z0
  have hSsub : S ⊆ A := Finset.sdiff_subset
  have hdivS : div ∈ S := Finset.mem_sdiff.mpr ⟨hdivA, hdiv_not⟩
  -- For every `X ⊆ S`, `|X| ≤ |N_T(X)|`, where `N_T(X) = T.filter (∃ a ∈ X, acc a b)`.
  let NT : α → Finset β := fun a => T.filter (fun b => acc a b)
  have hHall : ∀ X ⊆ S, X.card ≤ (X.biUnion NT).card := by
    intro X hXS
    have hdisj_XZ : Disjoint X Z0 := by
      rw [Finset.disjoint_left]
      intro a haX haZ
      exact (Finset.mem_sdiff.mp (hXS haX)).2 haZ
    have hXZ_sub : X ∪ Z0 ⊆ A := Finset.union_subset (hXS.trans hSsub) hZ0sub
    have hbiU : X.biUnion NT = N (X ∪ Z0) \ N Z0 := by
      ext b
      simp only [Finset.mem_biUnion, NT, T, N, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_union]
      constructor
      · rintro ⟨a, haX, ⟨hbB, hbnot⟩, hab⟩
        exact ⟨⟨hbB, a, Or.inl haX, hab⟩, fun ⟨_, _⟩ => hbnot ⟨hbB, ‹_›⟩⟩
      · rintro ⟨⟨hbB, a, haX | haZ, hab⟩, hbnot⟩
        · exact ⟨a, haX, ⟨hbB, fun h => hbnot h⟩, hab⟩
        · exfalso; exact hbnot ⟨hbB, a, haZ, hab⟩
    have hNsub : N Z0 ⊆ N (X ∪ Z0) := by
      intro b hb
      simp only [N, Finset.mem_filter, Finset.mem_union] at hb ⊢
      obtain ⟨hbB, a, haZ, hab⟩ := hb
      exact ⟨hbB, a, Or.inr haZ, hab⟩
    have hcard_diff : ((X.biUnion NT).card : ℤ) = ((N (X ∪ Z0)).card : ℤ) - ((N Z0).card : ℤ) := by
      have hle : (N Z0).card ≤ (N (X ∪ Z0)).card := Finset.card_le_card hNsub
      rw [hbiU, Finset.card_sdiff, Finset.inter_eq_left.mpr hNsub]
      omega
    have hcard_union : ((X ∪ Z0).card : ℤ) = (X.card : ℤ) + (Z0.card : ℤ) := by
      rw [Finset.card_union_of_disjoint hdisj_XZ]
      push_cast; ring
    by_cases hdivX : div ∈ X
    · -- If `div ∈ X`, then `N (X ∪ Z0) = B`!
      have hNB : N (X ∪ Z0) = B := by
        ext b
        simp only [N, Finset.mem_filter, Finset.mem_union]
        exact ⟨fun h => h.1, fun hbB => ⟨hbB, div, Or.inl hdivX, hdiv_all b hbB⟩⟩
      have hXZ_le_B : ((X ∪ Z0).card : ℤ) ≤ (B.card : ℤ) := by
        exact_mod_cast (Finset.card_le_card hXZ_sub).trans hcard
      have hNZ0_le_Z0 : ((N Z0).card : ℤ) ≤ (Z0.card : ℤ) := by
        dsimp [deficit] at hdef0; linarith
      rw [hNB] at hcard_diff
      omega
    · -- If `div ∉ X`, then `X ∪ Z0 ∈ P`, so `deficit (X ∪ Z0) ≤ deficit Z0`!
      have hmemP : X ∪ Z0 ∈ P := by
        simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, not_or]
        exact ⟨hXZ_sub, hdivX, hdiv_not⟩
      have hle := hZ0max (X ∪ Z0) hmemP
      dsimp [deficit] at hle
      omega
  -- Apply Mathlib's Hall's Marriage Theorem on the subtype `↥S`.
  let NT_sub : ↥S → Finset β := fun a => NT a.1
  have hHall_sub : ∀ X : Finset ↥S, X.card ≤ (X.biUnion NT_sub).card := by
    intro X
    let X' : Finset α := X.image Subtype.val
    have hX'_sub : X' ⊆ S := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨⟨x, hx⟩, _, rfl⟩
      exact hx
    have hcardX : X'.card = X.card := Finset.card_image_of_injective X Subtype.val_injective
    have hbiU_eq : X.biUnion NT_sub = X'.biUnion NT := by
      ext b
      simp [X', NT_sub]
    rw [← hcardX, hbiU_eq]
    exact hHall X' hX'_sub
  obtain ⟨f_sub, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective NT_sub).mp hHall_sub
  obtain ⟨b0, _⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr ⟨div, hdivA⟩) hcard)
  let f : α → β := fun a => if h : a ∈ S then f_sub ⟨a, h⟩ else b0
  refine ⟨S, f, Finset.sdiff_subset, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_sdiff.mpr ⟨hdivA, hdiv_not⟩
  · intro a ha a' ha' heq
    have haS : a ∈ S := Finset.mem_coe.mp ha
    have ha'S : a' ∈ S := Finset.mem_coe.mp ha'
    dsimp only [f] at heq
    rw [dif_pos haS, dif_pos ha'S] at heq
    have := hf_inj heq
    exact congrArg Subtype.val this
  · intro a ha
    have hmem : f a ∈ NT a := by
      simpa only [f, dif_pos ha] using hf_mem ⟨a, ha⟩
    simp only [NT, T, Finset.mem_filter, Finset.mem_sdiff] at hmem
    exact ⟨hmem.1.1, hmem.2⟩
  · intro a ha a' ha' hacc
    have haZ0 : a ∈ Z0 := by
      have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
      have haNotS : a ∉ S := (Finset.mem_sdiff.mp ha).2
      by_contra hnotZ
      exact haNotS (Finset.mem_sdiff.mpr ⟨haA, hnotZ⟩)
    have hmem : f a' ∈ NT a' := by
      simpa only [f, dif_pos ha'] using hf_mem ⟨a', ha'⟩
    simp only [NT, T, Finset.mem_filter, Finset.mem_sdiff] at hmem
    have hmemN : f a' ∈ N Z0 := Finset.mem_filter.mpr ⟨hmem.1.1, a, haZ0, hacc⟩
    exact hmem.1.2 hmemN

end OrdinalMMS5
