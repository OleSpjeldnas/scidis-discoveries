import OrdinalMMS5.Defs
import OrdinalMMS5.Matching

namespace OrdinalMMS5

open Finset BigOperators

/-! ## Structural Lemmas for `UnitWitness` -/

lemma UnitWitness.val_le_one {m d : ℕ} (w : UnitWitness m d) (i : Fin m) :
    w.val i ≤ 1 := by
  have hi : i ∈ Finset.univ.biUnion w.cell := by
    rw [w.cell_part.2]; exact Finset.mem_univ i
  rcases Finset.mem_biUnion.mp hi with ⟨j, _, hij⟩
  calc w.val i ≤ ∑ g ∈ w.cell j, w.val g :=
        Finset.single_le_sum (fun g _ => w.nonneg g) hij
    _ = 1 := w.cell_val j

lemma UnitWitness.pigeonhole_prefix {m d : ℕ} (w : UnitWitness m d) (r : ℕ)
    (S : Finset (Fin m)) (hcard : r * d < S.card) :
    ∃ j : Fin d, r + 1 ≤ (S ∩ w.cell j).card := by
  have hsum : ∑ j : Fin d, (S ∩ w.cell j).card = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨j, hgS, _⟩; exact hgS
      · intro hgS
        have hg : g ∈ Finset.univ.biUnion w.cell := by
          rw [w.cell_part.2]; exact Finset.mem_univ g
        rcases Finset.mem_biUnion.mp hg with ⟨j, _, hgj⟩
        exact ⟨j, hgS, hgj⟩
    · intro i _ j _ hij
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (w.cell_part.1 i j hij)
  by_contra hall
  push_neg at hall
  have hle : ∑ j : Fin d, (S ∩ w.cell j).card ≤ ∑ _j : Fin d, r :=
    Finset.sum_le_sum (fun j _ => Nat.lt_succ_iff.mp (hall j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  rw [mul_comm] at hle
  omega

/-- If `d ≥ 1` and `d < m`, then `g_{d-1} + g_d ≤ 1` (0-indexed). -/
lemma UnitWitness.pigeonhole_two {m d : ℕ} (w : UnitWitness m d) (hd : 1 ≤ d) (hm : d < m) :
    w.val ⟨d - 1, by omega⟩ + w.val ⟨d, hm⟩ ≤ 1 := by
  let S : Finset (Fin m) := Finset.univ.filter (fun g : Fin m => g.val ≤ d)
  have hScard : S.card = d + 1 := by
    have hbij : S = (Finset.range (d + 1)).attach.image (fun x => ⟨x.1, by
        have := Finset.mem_range.mp x.2; omega⟩) := by
      ext g
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hg
        exact ⟨g.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hg), Fin.ext rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
  obtain ⟨j, hj⟩ := w.pigeonhole_prefix 1 S (by omega)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ w.cell j).card)
  simp only [S, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have hpair : w.val a + w.val b ≤ 1 := by
    have hsub : ({a, b} : Finset (Fin m)) ⊆ w.cell j := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha.2
      · rw [Finset.mem_singleton.mp hx]; exact hb.2
    calc w.val a + w.val b = ∑ x ∈ ({a, b} : Finset (Fin m)), w.val x := by
          rw [Finset.sum_pair hab]
      _ ≤ ∑ x ∈ w.cell j, w.val x := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => w.nonneg x)
      _ = 1 := w.cell_val j
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · have ha' : a.val ≤ d - 1 := by omega
    have hb' : b.val ≤ d := hb.1
    have h1 : w.val ⟨d - 1, by omega⟩ ≤ w.val a := w.antitone ha'
    have h2 : w.val ⟨d, hm⟩ ≤ w.val b := w.antitone hb'
    linarith
  · have hb' : b.val ≤ d - 1 := by omega
    have ha' : a.val ≤ d := ha.1
    have h1 : w.val ⟨d - 1, by omega⟩ ≤ w.val b := w.antitone hb'
    have h2 : w.val ⟨d, hm⟩ ≤ w.val a := w.antitone ha'
    linarith

/-- If `d ≥ 1` and `2 * d < m`, then `g_{2d-2} + g_{2d-1} + g_{2d} ≤ 1` (0-indexed). -/
lemma UnitWitness.pigeonhole_three {m d : ℕ} (w : UnitWitness m d) (hd : 1 ≤ d) (hm : 2 * d < m) :
    w.val ⟨2 * d - 2, by omega⟩ + w.val ⟨2 * d - 1, by omega⟩ + w.val ⟨2 * d, hm⟩ ≤ 1 := by
  let S : Finset (Fin m) := Finset.univ.filter (fun g : Fin m => g.val ≤ 2 * d)
  have hScard : S.card = 2 * d + 1 := by
    have hbij : S = (Finset.range (2 * d + 1)).attach.image (fun x => ⟨x.1, by
        have := Finset.mem_range.mp x.2; omega⟩) := by
      ext g
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hg
        exact ⟨g.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hg), Fin.ext rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
  obtain ⟨j, hj⟩ := w.pigeonhole_prefix 2 S (by omega)
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hj
  -- Sort the 3 elements of `T`: `a < b < c`
  let L := T.sort (· ≤ ·)
  have hLlen : L.length = 3 := by rw [Finset.length_sort]; exact hTcard
  have hLnd : L.Nodup := Finset.sort_nodup _ _
  have hLsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  rcases List.length_eq_three.mp hLlen with ⟨a, b, c, hLeq⟩
  rw [hLeq] at hLnd hLsorted
  have haT : a ∈ T := (Finset.mem_sort (· ≤ ·)).mp (by change a ∈ L; rw [hLeq]; simp)
  have hbT : b ∈ T := (Finset.mem_sort (· ≤ ·)).mp (by change b ∈ L; rw [hLeq]; simp)
  have hcT : c ∈ T := (Finset.mem_sort (· ≤ ·)).mp (by change c ∈ L; rw [hLeq]; simp)
  have hab : a ≠ b := by simp [List.nodup_cons] at hLnd; exact hLnd.1.1
  have hac : a ≠ c := by simp [List.nodup_cons] at hLnd; exact hLnd.1.2
  have hbc : b ≠ c := by simp [List.nodup_cons] at hLnd; exact hLnd.2
  have hab_le : a ≤ b := by simp [List.pairwise_cons] at hLsorted; exact hLsorted.1.1
  have hbc_le : b ≤ c := by simp [List.pairwise_cons] at hLsorted; exact hLsorted.2
  have haS := hTsub haT; have hbS := hTsub hbT; have hcS := hTsub hcT
  simp only [S, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at haS hbS hcS
  have hab_lt : a.val < b.val := lt_of_le_of_ne hab_le (Fin.val_ne_of_ne hab)
  have hbc_lt : b.val < c.val := lt_of_le_of_ne hbc_le (Fin.val_ne_of_ne hbc)
  have hc_le : c.val ≤ 2 * d := hcS.1
  have hb_le : b.val ≤ 2 * d - 1 := by omega
  have ha_le : a.val ≤ 2 * d - 2 := by omega
  have hsub : ({a, b, c} : Finset (Fin m)) ⊆ w.cell j := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact haS.2
    · exact hbS.2
    · exact hcS.2
  have hsum_le : w.val a + w.val b + w.val c ≤ 1 := by
    have hsum_eq : ∑ x ∈ ({a, b, c} : Finset (Fin m)), w.val x = w.val a + w.val b + w.val c := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring
    calc w.val a + w.val b + w.val c
        = ∑ x ∈ ({a, b, c} : Finset (Fin m)), w.val x := hsum_eq.symm
      _ ≤ ∑ x ∈ w.cell j, w.val x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => w.nonneg x)
      _ = 1 := w.cell_val j
  have h1 : w.val ⟨2 * d - 2, by omega⟩ ≤ w.val a := w.antitone ha_le
  have h2 : w.val ⟨2 * d - 1, by omega⟩ ≤ w.val b := w.antitone hb_le
  have h3 : w.val ⟨2 * d, hm⟩ ≤ w.val c := w.antitone hc_le
  linarith

/-- If `∀ i, w.val i < 1`, then `2 * d ≤ m` (every unit cell has size `≥ 2`). -/
lemma UnitWitness.card_ge_two_mul_of_lt_one {m d : ℕ} (w : UnitWitness m d)
    (hlt : ∀ i : Fin m, w.val i < 1) : 2 * d ≤ m := by
  have hcell_ge2 : ∀ j : Fin d, 2 ≤ (w.cell j).card := by
    intro j
    by_contra hlt2
    have hle1 : (w.cell j).card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hempty : w.cell j = ∅ := Finset.card_eq_zero.mp h0
      have := w.cell_val j
      simp [bundleVal, hempty] at this
    · obtain ⟨g, hg⟩ := Finset.card_eq_one.mp h1
      have := w.cell_val j
      rw [hg] at this
      simp only [bundleVal, Finset.sum_singleton] at this
      linarith [hlt g]
  have hsum : ∑ j : Fin d, (w.cell j).card = m := by
    rw [← Finset.card_biUnion (fun a _ b _ hab => w.cell_part.1 a b hab), w.cell_part.2]
    simp
  have hge : 2 * d ≤ ∑ j : Fin d, (w.cell j).card := by
    calc 2 * d = ∑ _j : Fin d, 2 := by simp [mul_comm]
      _ ≤ ∑ j : Fin d, (w.cell j).card := Finset.sum_le_sum (fun j _ => hcell_ge2 j)
  omega

/-! ## Sub-instance Reductions (R1 and R2) -/

/-- Removing any single good `g` from a `UnitWitness m (d + 1)` leaves `mms d ≥ 1`. -/
lemma UnitWitness.mms_sdiff_singleton_ge_one {m d : ℕ} (hd : 0 < d) (w : UnitWitness m (d + 1))
    (g : Fin m) :
    1 ≤ mms (fun x : {x : Fin m // x ≠ g} => w.val x.1) d hd := by
  have hg : g ∈ Finset.univ.biUnion w.cell := by rw [w.cell_part.2]; exact Finset.mem_univ g
  rcases Finset.mem_biUnion.mp hg with ⟨j0, _, hgj0⟩
  -- Biject `Fin d` onto `{j : Fin (d + 1) // j ≠ j0}` via `j0.succAbove`.
  -- Put all goods from `w.cell j0 \ {g}` into bundle `0`.
  let P : Fin d → Finset {x : Fin m // x ≠ g} := fun k =>
    Finset.univ.filter (fun x =>
      x.1 ∈ w.cell (j0.succAbove k) ∨ (k.val = 0 ∧ x.1 ∈ w.cell j0))
  have hP : IsPartition d P := by
    constructor
    · intro a b hab
      rw [Finset.disjoint_left]
      intro x hxa hxb
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
      rcases hxa with ha | ⟨ha0, haj0⟩
      · rcases hxb with hb | ⟨_, hbj0⟩
        · exact Finset.disjoint_left.mp
            (w.cell_part.1 _ _ (fun h => hab (Fin.succAbove_right_injective h))) ha hb
        · exact Finset.disjoint_left.mp (w.cell_part.1 _ _ (Fin.succAbove_ne j0 a)) ha hbj0
      · rcases hxb with hb | ⟨hb0, _⟩
        · exact Finset.disjoint_left.mp (w.cell_part.1 _ _ (Fin.succAbove_ne j0 b).symm) haj0 hb
        · exact hab (Fin.ext (ha0.trans hb0.symm))
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, P, Finset.mem_filter]
      have hx : x.1 ∈ Finset.univ.biUnion w.cell := by rw [w.cell_part.2]; exact Finset.mem_univ x.1
      rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
      by_cases hjj0 : j = j0
      · subst hjj0
        exact ⟨⟨0, hd⟩, Or.inr ⟨rfl, hxj⟩⟩
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjj0
        exact ⟨k, Or.inl hxj⟩
  refine le_mms_of_partition _ d hd hP (fun k => ?_)
  have hsub : (w.cell (j0.succAbove k)).attach.image (fun y =>
      (⟨y.1, fun h => by
        subst h
        exact Finset.disjoint_left.mp (w.cell_part.1 _ _ (Fin.succAbove_ne j0 k)) y.2 hgj0⟩ :
        {x : Fin m // x ≠ g})) ⊆ P k := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl y.2
  have hsum_eq : ∑ x ∈ (w.cell (j0.succAbove k)).attach.image (fun y =>
      (⟨y.1, fun h => by
        subst h
        exact Finset.disjoint_left.mp (w.cell_part.1 _ _ (Fin.succAbove_ne j0 k)) y.2 hgj0⟩ :
        {x : Fin m // x ≠ g})), w.val x.1 = bundleVal w.val (w.cell (j0.succAbove k)) := by
    rw [Finset.sum_image]
    · unfold bundleVal; exact Finset.sum_attach _ _
    · intro a _ b _ hab
      exact Subtype.ext (congrArg (fun z : {x : Fin m // x ≠ g} => z.1) hab)
  calc (1 : ℝ) = bundleVal w.val (w.cell (j0.succAbove k)) := (w.cell_val _).symm
    _ ≤ bundleVal (fun x : {x : Fin m // x ≠ g} => w.val x.1) (P k) := by
        rw [← hsum_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => w.nonneg x.1)

/-- Removing any pair `{g1, g2}` with `w.val g1 + w.val g2 ≤ 1` from `UnitWitness m (d + 1)`
    leaves `mms d ≥ 1`. -/
lemma UnitWitness.mms_sdiff_pair_ge_one {m d : ℕ} (hd : 0 < d) (w : UnitWitness m (d + 1))
    (g1 g2 : Fin m) (hne : g1 ≠ g2) (hsum : w.val g1 + w.val g2 ≤ 1) :
    1 ≤ mms (fun x : {x : Fin m // x ≠ g1 ∧ x ≠ g2} => w.val x.1) d hd := by
  have hg1 : g1 ∈ Finset.univ.biUnion w.cell := by rw [w.cell_part.2]; exact Finset.mem_univ g1
  have hg2 : g2 ∈ Finset.univ.biUnion w.cell := by rw [w.cell_part.2]; exact Finset.mem_univ g2
  rcases Finset.mem_biUnion.mp hg1 with ⟨j1, _, hgj1⟩
  rcases Finset.mem_biUnion.mp hg2 with ⟨j2, _, hgj2⟩
  by_cases hj12 : j1 = j2
  · -- Same cell: identical to deleting `j1`!
    subst hj12
    let P : Fin d → Finset {x : Fin m // x ≠ g1 ∧ x ≠ g2} := fun k =>
      Finset.univ.filter (fun x =>
        x.1 ∈ w.cell (j1.succAbove k) ∨ (k.val = 0 ∧ x.1 ∈ w.cell j1))
    have hP : IsPartition d P := by
      constructor
      · intro a b hab
        rw [Finset.disjoint_left]
        intro x hxa hxb
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
        rcases hxa with ha | ⟨ha0, haj1⟩
        · rcases hxb with hb | ⟨_, hbj1⟩
          · exact Finset.disjoint_left.mp
              (w.cell_part.1 _ _ (fun h => hab (Fin.succAbove_right_injective h))) ha hb
          · exact Finset.disjoint_left.mp (w.cell_part.1 _ _ (Fin.succAbove_ne j1 a)) ha hbj1
        · rcases hxb with hb | ⟨hb0, _⟩
          · exact Finset.disjoint_left.mp (w.cell_part.1 _ _ (Fin.succAbove_ne j1 b).symm) haj1 hb
          · exact hab (Fin.ext (ha0.trans hb0.symm))
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, P, Finset.mem_filter]
        have hx : x.1 ∈ Finset.univ.biUnion w.cell := by rw [w.cell_part.2]; exact Finset.mem_univ x.1
        rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
        by_cases hjj1 : j = j1
        · subst hjj1; exact ⟨⟨0, hd⟩, Or.inr ⟨rfl, hxj⟩⟩
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjj1
          exact ⟨k, Or.inl hxj⟩
    refine le_mms_of_partition _ d hd hP (fun k => ?_)
    have hsub : (w.cell (j1.succAbove k)).attach.image (fun y =>
        (⟨y.1, ⟨fun h => by subst h; exact Finset.disjoint_left.mp (w.cell_part.1 _ _ (Fin.succAbove_ne j1 k)) y.2 hgj1,
               fun h => by subst h; exact Finset.disjoint_left.mp (w.cell_part.1 _ _ (Fin.succAbove_ne j1 k)) y.2 hgj2⟩⟩ :
          {x : Fin m // x ≠ g1 ∧ x ≠ g2})) ⊆ P k := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inl y.2
    have hsum_eq : ∑ x ∈ (w.cell (j1.succAbove k)).attach.image (fun y =>
        (⟨y.1, ⟨fun h => by subst h; exact Finset.disjoint_left.mp (w.cell_part.1 _ _ (Fin.succAbove_ne j1 k)) y.2 hgj1,
               fun h => by subst h; exact Finset.disjoint_left.mp (w.cell_part.1 _ _ (Fin.succAbove_ne j1 k)) y.2 hgj2⟩⟩ :
          {x : Fin m // x ≠ g1 ∧ x ≠ g2})), w.val x.1 = bundleVal w.val (w.cell (j1.succAbove k)) := by
      rw [Finset.sum_image]
      · unfold bundleVal; exact Finset.sum_attach _ _
      · intro a _ b _ hab; exact Subtype.ext (congrArg (fun z : {x : Fin m // x ≠ g1 ∧ x ≠ g2} => z.1) hab)
    calc (1 : ℝ) = bundleVal w.val (w.cell (j1.succAbove k)) := (w.cell_val _).symm
      _ ≤ bundleVal (fun x : {x : Fin m // x ≠ g1 ∧ x ≠ g2} => w.val x.1) (P k) := by
          rw [← hsum_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => w.nonneg x.1)
  · -- Different cells `j1 ≠ j2`: merge `(w.cell j1 \ {g1}) ∪ (w.cell j2 \ {g2})` into the cell
    -- indexed by `k2` where `j1.succAbove k2 = j2`!
    obtain ⟨k2, hk2⟩ := Fin.exists_succAbove_eq (Ne.symm hj12)
    let P : Fin d → Finset {x : Fin m // x ≠ g1 ∧ x ≠ g2} := fun k =>
      Finset.univ.filter (fun x =>
        if k = k2 then x.1 ∈ w.cell j1 ∨ x.1 ∈ w.cell j2
        else x.1 ∈ w.cell (j1.succAbove k))
    have hP : IsPartition d P := by
      constructor
      · intro a b hab
        rw [Finset.disjoint_left]
        intro x hxa hxb
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
        by_cases ha : a = k2
        · subst a
          have hb : b ≠ k2 := Ne.symm hab
          simp only [↓reduceIte, hb] at hxa hxb
          rcases hxa with h1 | h2
          · exact Finset.disjoint_left.mp (w.cell_part.1 _ _ (Fin.succAbove_ne j1 b).symm) h1 hxb
          · rw [← hk2] at h2
            exact Finset.disjoint_left.mp
              (w.cell_part.1 _ _ (fun h => hab (Fin.succAbove_right_injective h))) h2 hxb
        · by_cases hb : b = k2
          · subst b
            simp only [ha, ↓reduceIte] at hxa hxb
            rcases hxb with h1 | h2
            · exact Finset.disjoint_left.mp (w.cell_part.1 _ _ (Fin.succAbove_ne j1 a)) hxa h1
            · rw [← hk2] at h2
              exact Finset.disjoint_left.mp
                (w.cell_part.1 _ _ (fun h => hab (Fin.succAbove_right_injective h))) hxa h2
          · simp only [ha, hb, ↓reduceIte] at hxa hxb
            exact Finset.disjoint_left.mp
              (w.cell_part.1 _ _ (fun h => hab (Fin.succAbove_right_injective h))) hxa hxb
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, P, Finset.mem_filter]
        have hx : x.1 ∈ Finset.univ.biUnion w.cell := by rw [w.cell_part.2]; exact Finset.mem_univ x.1
        rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
        by_cases hjj1 : j = j1
        · subst hjj1; exact ⟨k2, by simp [hxj]⟩
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjj1
          by_cases hkk2 : k = k2
          · subst k; rw [hk2] at hxj; exact ⟨k2, by simp [hxj]⟩
          · exact ⟨k, by simp [hkk2, hxj]⟩
    refine le_mms_of_partition _ d hd hP (fun k => ?_)
    by_cases hkk2 : k = k2
    · subst k
      -- Value of `P k2` is `w(C_{j1} \ {g1}) + w(C_{j2} \ {g2}) = (1 - w g1) + (1 - w g2) ≥ 1`.
      have hval_eq : bundleVal (fun x : {x : Fin m // x ≠ g1 ∧ x ≠ g2} => w.val x.1) (P k2) =
          (bundleVal w.val (w.cell j1) - w.val g1) + (bundleVal w.val (w.cell j2) - w.val g2) := by
        have hdisj : Disjoint (w.cell j1) (w.cell j2) := w.cell_part.1 j1 j2 hj12
        have hPeq : (P k2).image Subtype.val = (w.cell j1).erase g1 ∪ (w.cell j2).erase g2 := by
          ext y
          simp only [Finset.mem_image, P, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte,
            Finset.mem_union, Finset.mem_erase, Subtype.exists]
          constructor
          · rintro ⟨z, ⟨hz1, hz2⟩, hz12, rfl⟩
            rcases hz12 with h1 | h2
            · exact Or.inl ⟨hz1, h1⟩
            · exact Or.inr ⟨hz2, h2⟩
          · rintro (⟨hy1, h1⟩ | ⟨hy2, h2⟩)
            · have hy2 : y ≠ g2 := fun h => by
                subst h; exact Finset.disjoint_left.mp hdisj h1 hgj2
              exact ⟨y, ⟨hy1, hy2⟩, Or.inl h1, rfl⟩
            · have hy1 : y ≠ g1 := fun h => by
                subst h; exact Finset.disjoint_left.mp hdisj hgj1 h2
              exact ⟨y, ⟨hy1, hy2⟩, Or.inr h2, rfl⟩
        unfold bundleVal
        have hsum1 : ∑ x ∈ P k2, w.val x.1 = ∑ y ∈ (P k2).image Subtype.val, w.val y :=
          (Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)).symm
        rw [hsum1, hPeq, Finset.sum_union (Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hdisj)]
        rw [Finset.sum_erase_eq_sub hgj1, Finset.sum_erase_eq_sub hgj2]
      rw [hval_eq, w.cell_val j1, w.cell_val j2]
      linarith
    · have hne1 : j1.succAbove k ≠ j1 := Fin.succAbove_ne j1 k
      have hne2 : j1.succAbove k ≠ j2 := fun h => hkk2 (Fin.succAbove_right_injective (h.trans hk2.symm))
      have hsub : (w.cell (j1.succAbove k)).attach.image (fun y =>
          (⟨y.1, ⟨fun h => by subst h; exact Finset.disjoint_left.mp (w.cell_part.1 _ _ hne1) y.2 hgj1,
                 fun h => by subst h; exact Finset.disjoint_left.mp (w.cell_part.1 _ _ hne2) y.2 hgj2⟩⟩ :
            {x : Fin m // x ≠ g1 ∧ x ≠ g2})) ⊆ P k := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, hkk2, ↓reduceIte]
        exact y.2
      have hsum_eq : ∑ x ∈ (w.cell (j1.succAbove k)).attach.image (fun y =>
          (⟨y.1, ⟨fun h => by subst h; exact Finset.disjoint_left.mp (w.cell_part.1 _ _ hne1) y.2 hgj1,
                 fun h => by subst h; exact Finset.disjoint_left.mp (w.cell_part.1 _ _ hne2) y.2 hgj2⟩⟩ :
            {x : Fin m // x ≠ g1 ∧ x ≠ g2})), w.val x.1 = bundleVal w.val (w.cell (j1.succAbove k)) := by
        rw [Finset.sum_image]
        · unfold bundleVal; exact Finset.sum_attach _ _
        · intro a _ b _ hab; exact Subtype.ext (congrArg (fun z : {x : Fin m // x ≠ g1 ∧ x ≠ g2} => z.1) hab)
      calc (1 : ℝ) = bundleVal w.val (w.cell (j1.succAbove k)) := (w.cell_val _).symm
        _ ≤ bundleVal (fun x : {x : Fin m // x ≠ g1 ∧ x ≠ g2} => w.val x.1) (P k) := by
            rw [← hsum_eq]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => w.nonneg x.1)

private lemma mms_le_of_equiv {M₁ M₂ : Type*} [Fintype M₁] [DecidableEq M₁] [Fintype M₂] [DecidableEq M₂]
    (e : M₁ ≃ M₂) (v₁ : M₁ → ℝ) (v₂ : M₂ → ℝ) (hv : ∀ x, v₂ (e x) = v₁ x)
    (d : ℕ) (hd : 0 < d) : mms v₁ d hd ≤ mms v₂ d hd := by
  obtain ⟨P, hPpart, hPval⟩ := exists_mms_partition v₁ d hd
  refine le_mms_of_partition v₂ d hd (P := fun i => (P i).map e.toEmbedding) ⟨?_, ?_⟩ ?_
  · intro a b hab; exact (Finset.disjoint_map e.toEmbedding).mpr (hPpart.1 a b hab)
  · ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, Equiv.toEmbedding_apply, iff_true]
    have hy : e.symm y ∈ Finset.univ.biUnion P := by rw [hPpart.2]; exact Finset.mem_univ _
    rcases Finset.mem_biUnion.mp hy with ⟨i, _, hi⟩
    exact ⟨i, e.symm y, hi, e.apply_symm_apply y⟩
  · intro i
    have hval : bundleVal v₂ ((P i).map e.toEmbedding) = bundleVal v₁ (P i) := by
      unfold bundleVal; rw [Finset.sum_map]; exact Finset.sum_congr rfl (fun x _ => hv x)
    rw [hval]; exact hPval i

private lemma mms_le_of_subtype_iff {M : Type*} [Fintype M] [DecidableEq M]
    {p q : M → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ x, p x ↔ q x) (v : M → ℝ) (d : ℕ) (hd : 0 < d) :
    mms (fun x : {x : M // p x} => v x.1) d hd ≤ mms (fun x : {x : M // q x} => v x.1) d hd :=
  mms_le_of_equiv (Equiv.subtypeEquivRight hpq) (fun x => v x.1) (fun x => v x.1) (fun _ => rfl) d hd

/-- Generic 1-agent reduction helper: if agent `i0` accepts bundle `B` and every other agent `j ≠ i0`
    has `mms (n + 1) ≥ 1` on `M \ B`, then an `(n + 1)`-agent solution yields an `(n + 2)`-agent solution. -/
lemma reduce_one_agent {n m : ℕ} (hn : 0 < n)
    (h_prev : ∀ {M : Type} [Fintype M] [DecidableEq M]
      (v : Fin n → M → ℝ) (hv : ∀ i g, 0 ≤ v i g),
      ∃ A : Fin n → Finset M, IsPartition n A ∧
        ∀ i : Fin n, mms (v i) (n + 1) (Nat.succ_pos n) ≤ bundleVal (v i) (A i))
    (w : Fin (n + 1) → UnitWitness m (n + 2))
    (i0 : Fin (n + 1)) (B : Finset (Fin m))
    (hB0 : 1 ≤ bundleVal (w i0).val B)
    (hBrest : ∀ j : Fin (n + 1), j ≠ i0 →
      1 ≤ mms (fun x : {x : Fin m // x ∉ B} => (w j).val x.1) (n + 1) (Nat.succ_pos n)) :
    ∃ A : Fin (n + 1) → Finset (Fin m), IsPartition (n + 1) A ∧
      ∀ i : Fin (n + 1), 1 ≤ bundleVal (w i).val (A i) := by
  let M' := {x : Fin m // x ∉ B}
  let v' : Fin n → M' → ℝ := fun k x => (w (i0.succAbove k)).val x.1
  obtain ⟨A', hA'part, hA'val⟩ := h_prev (M := M') v' (fun k x => (w (i0.succAbove k)).nonneg x.1)
  let A : Fin (n + 1) → Finset (Fin m) := fun i =>
    if h : i = i0 then B
    else (A' (Fin.exists_succAbove_eq h).choose).image Subtype.val
  have hA_succ : ∀ k : Fin n, A (i0.succAbove k) = (A' k).image Subtype.val := by
    intro k
    have hne : i0.succAbove k ≠ i0 := Fin.succAbove_ne i0 k
    simp only [A, dif_neg hne]
    have hch : (Fin.exists_succAbove_eq hne).choose = k :=
      Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec
    rw [hch]
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    by_cases ha : a = i0
    · subst ha
      obtain ⟨kb, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hab)
      rw [hA_succ kb]
      simp only [A, ↓reduceDIte]
      rw [Finset.disjoint_left]
      intro g hgB hgimg
      rcases Finset.mem_image.mp hgimg with ⟨⟨x, hx⟩, _, rfl⟩
      exact hx hgB
    · obtain ⟨ka, rfl⟩ := Fin.exists_succAbove_eq ha
      by_cases hb : b = i0
      · subst hb
        rw [hA_succ ka]
        simp only [A, ↓reduceDIte]
        rw [Finset.disjoint_right]
        intro g hgB hgimg
        rcases Finset.mem_image.mp hgimg with ⟨⟨x, hx⟩, _, rfl⟩
        exact hx hgB
      · obtain ⟨kb, rfl⟩ := Fin.exists_succAbove_eq hb
        rw [hA_succ ka, hA_succ kb]
        have hkab : ka ≠ kb := fun h => hab (by rw [h])
        rw [Finset.disjoint_left]
        intro g hga hgb
        rcases Finset.mem_image.mp hga with ⟨xa, hxa, rfl⟩
        rcases Finset.mem_image.mp hgb with ⟨xb, hxb, heq⟩
        exact Finset.disjoint_left.mp (hA'part.1 ka kb hkab) hxa (Subtype.val_injective heq ▸ hxb)
  · ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hgB : g ∈ B
    · exact ⟨i0, by simp [A, hgB]⟩
    · have hg' : (⟨g, hgB⟩ : M') ∈ Finset.univ.biUnion A' := by
        rw [hA'part.2]; exact Finset.mem_univ _
      rcases Finset.mem_biUnion.mp hg' with ⟨k, _, hgk⟩
      refine ⟨i0.succAbove k, ?_⟩
      rw [hA_succ k]
      exact Finset.mem_image.mpr ⟨⟨g, hgB⟩, hgk, rfl⟩
  · intro i
    by_cases hi : i = i0
    · subst hi; simpa [A] using hB0
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [hA_succ k]
      unfold bundleVal
      rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
      exact (hBrest (i0.succAbove k) (Fin.succAbove_ne i0 k)).trans (hA'val k)

/-! ## Minimal Fill and Single-Balanced Loop (`r ≤ 3`) -/

/-- Minimal fill lemma: if `bundleVal v init < 1 ≤ bundleVal v (init ∪ pool)` with `Disjoint init pool`,
    there exists `T ⊆ pool` and `t ∈ T` such that `1 ≤ bundleVal v (init ∪ T)` and
    `bundleVal v (init ∪ (T.erase t)) < 1` (hence `bundleVal v (init ∪ T) < 1 + v t`). -/
lemma exists_minimal_fill {m : ℕ} (v : Fin m → ℝ)
    (init pool : Finset (Fin m)) (hdisj : Disjoint init pool)
    (hlt : bundleVal v init < 1) (hge : 1 ≤ bundleVal v (init ∪ pool)) :
    ∃ (T : Finset (Fin m)) (t : Fin m),
      T ⊆ pool ∧ t ∈ T ∧
      1 ≤ bundleVal v (init ∪ T) ∧
      bundleVal v (init ∪ T) < 1 + v t := by
  let P := pool.powerset.filter (fun T => 1 ≤ bundleVal v (init ∪ T))
  have hPne : P.Nonempty := ⟨pool, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hge⟩⟩
  obtain ⟨T, hTP, hTmin⟩ := Finset.exists_min_image P Finset.card hPne
  simp only [P, Finset.mem_filter, Finset.mem_powerset] at hTP
  have hTne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.union_empty] at hTP
    linarith
  obtain ⟨t, htT⟩ := hTne
  have hnotP : T.erase t ∉ P := by
    intro hmem
    have hle := hTmin (T.erase t) hmem
    have hlt_card : (T.erase t).card < T.card := Finset.card_erase_lt_of_mem htT
    omega
  have herase_lt : bundleVal v (init ∪ T.erase t) < 1 := by
    by_contra hge'
    push_neg at hge'
    exact hnotP (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset t T).trans hTP.1), hge'⟩)
  have ht_not_init : t ∉ init := Finset.disjoint_right.mp hdisj (hTP.1 htT)
  have hunion : init ∪ T = insert t (init ∪ T.erase t) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (h | h)
      · exact Or.inr (Or.inl h)
      · by_cases hxt : x = t
        · exact Or.inl hxt
        · exact Or.inr (Or.inr ⟨hxt, h⟩)
    · rintro (rfl | h | ⟨_, h⟩)
      · exact Or.inr htT
      · exact Or.inl h
      · exact Or.inr h
  have ht_not_er : t ∉ init ∪ T.erase t := by
    simp [ht_not_init]
  have hval_eq : bundleVal v (init ∪ T) = v t + bundleVal v (init ∪ T.erase t) := by
    rw [hunion]
    unfold bundleVal
    rw [Finset.sum_insert ht_not_er]
  exact ⟨T, t, hTP.1, htT, hTP.2, by linarith⟩

/-- **Single-Balanced Loop (`r ≤ 3`)**:
    Given `d ≥ 4`, `m > d`, `1 ≤ |A| ≤ 3` remaining agents, and remaining goods `M' ⊆ Fin m` such that:
    - `H := M' ∩ {g | g.val < d - 1}` has `|H| = |A|`,
    - every agent `a ∈ A` has `w a` satisfying R1 (`g_0 < 1`) and R2 (`g_{d-1} + g_d < 1`),
    - every agent `a ∈ A` values `M'` strictly above `|A| + 1`,
    then `M'` can be partitioned among `A` so every `a ∈ A` receives value `≥ 1`. -/
theorem single_balanced_loop {α : Type*} [DecidableEq α] {m d : ℕ} (hd : 4 ≤ d) (hm : d < m)
    (w : α → UnitWitness m d)
    (hR1 : ∀ a, (w a).val ⟨0, by omega⟩ < 1)
    (hR2 : ∀ a, (w a).val ⟨d - 1, by omega⟩ + (w a).val ⟨d, hm⟩ < 1) :
    ∀ (r : ℕ), 1 ≤ r → r ≤ 3 →
      ∀ (A : Finset α) (M' : Finset (Fin m)),
        A.card = r →
        (M'.filter (fun g : Fin m => g.val < d - 1)).card = r →
        (∀ a ∈ A, (r : ℝ) + 1 < bundleVal (w a).val M') →
        ∃ alloc : α → Finset (Fin m),
          (∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (alloc a) (alloc b)) ∧
          A.biUnion alloc = M' ∧
          (∀ a ∈ A, 1 ≤ bundleVal (w a).val (alloc a)) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr1 hr3 A M' hAcard hHcard hMval
    let H := M'.filter (fun g : Fin m => g.val < d - 1)
    let pool := M' \ H
    have hHsub : H ⊆ M' := Finset.filter_subset _ _
    have hdisj_Hp : Disjoint H pool := Finset.disjoint_sdiff
    have hHp_union : H ∪ pool = M' := Finset.union_sdiff_of_subset hHsub
    have hpool_ge : ∀ g ∈ pool, d - 1 ≤ g.val := by
      intro g hg
      have := Finset.mem_sdiff.mp hg
      simp only [H, Finset.mem_filter, not_and, not_lt] at this
      exact this.2 this.1
    obtain ⟨div, hdivA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    -- Step 1: `div` constructs `r` single-balanced bundles `B : Fin r → Finset (Fin m)` covering `M'`,
    -- each containing exactly 1 element of `H` and having value `≥ 1` for `w div`.
    have hexB : ∃ B : Fin r → Finset (Fin m),
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
        Finset.univ.biUnion B = M' ∧
        (∀ i, (B i ∩ H).card = 1) ∧
        (∀ i, 1 ≤ bundleVal (w div).val (B i)) := by
      -- Enumerate `H` by `e : Fin r ≃ H`
      let e : Fin r ≃ {g : Fin m // g ∈ H} := (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe]; exact hHcard)).symm
      have h_val_lt1 : ∀ g : Fin m, (w div).val g < 1 := fun g =>
        lt_of_le_of_lt ((w div).antitone (Nat.zero_le g.val)) (hR1 div)
      have h_pair_lt1 : ∀ t1 t2 : Fin m, t1 ∈ pool → t2 ∈ pool → t1 ≠ t2 →
          (w div).val t1 + (w div).val t2 < 1 := by
        intro t1 t2 ht1 ht2 hne
        have h1 := hpool_ge t1 ht1
        have h2 := hpool_ge t2 ht2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have : (w div).val t1 ≤ (w div).val ⟨d - 1, by omega⟩ := (w div).antitone h1
          have : (w div).val t2 ≤ (w div).val ⟨d, hm⟩ := (w div).antitone (by change d ≤ t2.val; omega)
          linarith [hR2 div]
        · have : (w div).val t2 ≤ (w div).val ⟨d - 1, by omega⟩ := (w div).antitone h2
          have : (w div).val t1 ≤ (w div).val ⟨d, hm⟩ := (w div).antitone (by change d ≤ t1.val; omega)
          linarith [hR2 div]
      rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl
      · -- `r = 1`: single bundle `M'`
        refine ⟨fun _ => M', ?_, ?_, ?_, ?_⟩
        · intro i j hij; exfalso; exact hij (Subsingleton.elim i j)
        · simp
        · intro i; rw [Finset.inter_eq_right.mpr hHsub]; exact hHcard
        · intro i; linarith [hMval div hdivA]
      · -- `r = 2`: minimal fill for bundle 0, remainder for bundle 1
        let h0 : Fin m := (e 0).1
        let h1 : Fin m := (e 1).1
        have hh0H : h0 ∈ H := (e 0).2
        have hh1H : h1 ∈ H := (e 1).2
        have hh01 : h0 ≠ h1 := fun h => by
          have : e 0 = e 1 := Subtype.ext h
          exact absurd (e.injective this) (by decide)
        have hHeq : H = {h0, h1} := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            obtain ⟨k, hk⟩ := e.surjective ⟨x, hx⟩
            fin_cases k
            · have hk' : (e 0).1 = x := congrArg Subtype.val hk
              simp [h0, hk']
            · have hk' : (e 1).1 = x := congrArg Subtype.val hk
              simp [h1, hk']
          · rw [Finset.card_pair hh01, hHcard]
        have hdisj0 : Disjoint ({h0} : Finset (Fin m)) pool :=
          Disjoint.mono_left (Finset.singleton_subset_iff.mpr hh0H) hdisj_Hp
        have hge0 : 1 ≤ bundleVal (w div).val ({h0} ∪ pool) := by
          have hMsplit : bundleVal (w div).val M' = (w div).val h1 + bundleVal (w div).val ({h0} ∪ pool) := by
            have hMeq : M' = insert h1 ({h0} ∪ pool) := by
              rw [← hHp_union, hHeq]; ext x
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
              tauto
            have hh1_not : h1 ∉ ({h0} : Finset (Fin m)) ∪ pool := by
              simp [hh01.symm, Finset.disjoint_left.mp hdisj_Hp hh1H]
            rw [hMeq]; unfold bundleVal; rw [Finset.sum_insert hh1_not]
          have h1' := hMval div hdivA
          norm_num at h1'
          have h2' := h_val_lt1 h1
          linarith
        obtain ⟨T0, t0, hT0sub, ht0T0, hB0ge, hB0lt⟩ :=
          exists_minimal_fill (w div).val {h0} pool hdisj0
            (by simpa [bundleVal] using h_val_lt1 h0) hge0
        let B : Fin 2 → Finset (Fin m) := fun i =>
          if i = 0 then {h0} ∪ T0 else {h1} ∪ (pool \ T0)
        have hB0_eq : B 0 = {h0} ∪ T0 := by simp [B]
        have hB1_eq : B 1 = {h1} ∪ (pool \ T0) := by simp [B]
        have hdisj01 : Disjoint (B 0) (B 1) := by
          rw [hB0_eq, hB1_eq, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          refine ⟨⟨Finset.disjoint_singleton.mpr hh01, Disjoint.mono_right Finset.sdiff_subset hdisj0⟩,
                  ⟨Disjoint.mono_left hT0sub (Disjoint.mono_right (Finset.singleton_subset_iff.mpr hh1H) hdisj_Hp.symm),
                   Finset.disjoint_sdiff⟩⟩
        have hunion01 : B 0 ∪ B 1 = M' := by
          ext x
          rw [hB0_eq, hB1_eq, ← hHp_union, hHeq]
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
          constructor
          · rintro ((rfl | hx) | (rfl | ⟨hx, _⟩))
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr (hT0sub hx)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr hx
          · rintro ((rfl | rfl) | hx)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr (Or.inl rfl)
            · by_cases hxT : x ∈ T0
              · exact Or.inl (Or.inr hxT)
              · exact Or.inr (Or.inr ⟨hx, hxT⟩)
        refine ⟨B, ?_, ?_, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact hdisj01
          · exact hdisj01.symm
          · exact absurd rfl hij
        · rw [← hunion01]; ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two, Finset.mem_union]
        · intro i
          fin_cases i
          · change (B 0 ∩ H).card = 1
            have : B 0 ∩ H = {h0} := by
              rw [hB0_eq]; ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
              exact ⟨fun ⟨hx, hxH⟩ => hx.elim id (fun h => absurd hxH (Finset.disjoint_right.mp hdisj_Hp (hT0sub h))),
                     fun hx => ⟨Or.inl hx, hx ▸ hh0H⟩⟩
            rw [this]; simp
          · change (B 1 ∩ H).card = 1
            have : B 1 ∩ H = {h1} := by
              rw [hB1_eq]; ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff]
              exact ⟨fun ⟨hx, hxH⟩ => hx.elim id (fun ⟨h, _⟩ => absurd hxH (Finset.disjoint_right.mp hdisj_Hp h)),
                     fun hx => ⟨Or.inl hx, hx ▸ hh1H⟩⟩
            rw [this]; simp
        · intro i
          fin_cases i
          · change 1 ≤ bundleVal (w div).val (B 0)
            rw [hB0_eq]; exact hB0ge
          · change 1 ≤ bundleVal (w div).val (B 1)
            have hsumM : bundleVal (w div).val M' = bundleVal (w div).val (B 0) + bundleVal (w div).val (B 1) := by
              rw [← hunion01]; unfold bundleVal; rw [Finset.sum_union hdisj01]
            rw [hB0_eq] at hsumM
            have h1' := hMval div hdivA
            norm_num at h1'
            have h2' := h_val_lt1 t0
            linarith
      · -- `r = 3`: minimal fill for bundle 0, minimal fill for bundle 1, remainder for bundle 2
        let h0 : Fin m := (e 0).1
        let h1 : Fin m := (e 1).1
        let h2 : Fin m := (e 2).1
        have hh0H : h0 ∈ H := (e 0).2
        have hh1H : h1 ∈ H := (e 1).2
        have hh2H : h2 ∈ H := (e 2).2
        have hh01 : h0 ≠ h1 := fun h => absurd (e.injective (Subtype.ext h)) (by decide)
        have hh02 : h0 ≠ h2 := fun h => absurd (e.injective (Subtype.ext h)) (by decide)
        have hh12 : h1 ≠ h2 := fun h => absurd (e.injective (Subtype.ext h)) (by decide)
        have hHeq : H = {h0, h1, h2} := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            obtain ⟨k, hk⟩ := e.surjective ⟨x, hx⟩
            fin_cases k
            · have hk' : (e 0).1 = x := congrArg Subtype.val hk; simp [h0, hk']
            · have hk' : (e 1).1 = x := congrArg Subtype.val hk; simp [h1, hk']
            · have hk' : (e 2).1 = x := congrArg Subtype.val hk; simp [h2, hk']
          · rw [Finset.card_insert_of_notMem (by simp [hh01, hh02]), Finset.card_pair hh12, hHcard]
        have hdisj0 : Disjoint ({h0} : Finset (Fin m)) pool :=
          Disjoint.mono_left (Finset.singleton_subset_iff.mpr hh0H) hdisj_Hp
        have hge0 : 1 ≤ bundleVal (w div).val ({h0} ∪ pool) := by
          have hMeq : M' = insert h1 (insert h2 ({h0} ∪ pool)) := by
            rw [← hHp_union, hHeq]; ext x; simp; tauto
          have hh2_not : h2 ∉ ({h0} : Finset (Fin m)) ∪ pool := by
            simp [hh02.symm, Finset.disjoint_left.mp hdisj_Hp hh2H]
          have hh1_not : h1 ∉ insert h2 (({h0} : Finset (Fin m)) ∪ pool) := by
            simp [hh12, hh01.symm, Finset.disjoint_left.mp hdisj_Hp hh1H]
          have hMsplit : bundleVal (w div).val M' =
              (w div).val h1 + (w div).val h2 + bundleVal (w div).val ({h0} ∪ pool) := by
            rw [hMeq]; unfold bundleVal
            rw [Finset.sum_insert hh1_not, Finset.sum_insert hh2_not]; ring
          have hM' := hMval div hdivA; norm_num at hM'
          linarith [hM', h_val_lt1 h1, h_val_lt1 h2]
        obtain ⟨T0, t0, hT0sub, ht0T0, hB0ge, hB0lt⟩ :=
          exists_minimal_fill (w div).val {h0} pool hdisj0
            (by simpa [bundleVal] using h_val_lt1 h0) hge0
        let pool1 := pool \ T0
        have hdisj1 : Disjoint ({h1} : Finset (Fin m)) pool1 :=
          Disjoint.mono (Finset.singleton_subset_iff.mpr hh1H) Finset.sdiff_subset hdisj_Hp
        have hge1 : 1 ≤ bundleVal (w div).val ({h1} ∪ pool1) := by
          have hMsplit : bundleVal (w div).val M' =
              bundleVal (w div).val ({h0} ∪ T0) + (w div).val h2 + bundleVal (w div).val ({h1} ∪ pool1) := by
            have hMeq : M' = ({h0} ∪ T0) ∪ insert h2 ({h1} ∪ pool1) := by
              rw [← hHp_union, hHeq]; ext x
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, pool1, Finset.mem_sdiff]
              constructor
              · rintro ((rfl | rfl | rfl) | hx)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inl rfl)
                · by_cases hxT : x ∈ T0
                  · exact Or.inl (Or.inr hxT)
                  · exact Or.inr (Or.inr (Or.inr ⟨hx, hxT⟩))
              · rintro ((rfl | hx) | (rfl | rfl | ⟨hx, _⟩))
                · exact Or.inl (Or.inl rfl)
                · exact Or.inr (hT0sub hx)
                · exact Or.inl (Or.inr (Or.inr rfl))
                · exact Or.inl (Or.inr (Or.inl rfl))
                · exact Or.inr hx
            have hD1 : Disjoint ({h0} ∪ T0) (insert h2 ({h1} ∪ pool1)) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, pool1, Finset.mem_sdiff] at hx1 hx2
              rcases hx1 with rfl | hxT
              · rcases hx2 with h | h | ⟨h, _⟩
                · exact hh02 h
                · exact hh01 h
                · exact Finset.disjoint_left.mp hdisj_Hp hh0H h
              · rcases hx2 with rfl | rfl | ⟨_, hnotT⟩
                · exact Finset.disjoint_left.mp hdisj_Hp hh2H (hT0sub hxT)
                · exact Finset.disjoint_left.mp hdisj_Hp hh1H (hT0sub hxT)
                · exact hnotT hxT
            have hh2_not : h2 ∉ ({h1} : Finset (Fin m)) ∪ pool1 := by
              simp only [Finset.mem_union, Finset.mem_singleton, pool1, Finset.mem_sdiff, not_or]
              exact ⟨hh12.symm, fun ⟨h, _⟩ => Finset.disjoint_left.mp hdisj_Hp hh2H h⟩
            rw [hMeq]; unfold bundleVal
            rw [Finset.sum_union hD1, Finset.sum_insert hh2_not]; ring
          have hM' := hMval div hdivA; norm_num at hM'
          linarith [hM', hB0lt, h_val_lt1 t0, h_val_lt1 h2]
        obtain ⟨T1, t1, hT1sub, ht1T1, hB1ge, hB1lt⟩ :=
          exists_minimal_fill (w div).val {h1} pool1 hdisj1
            (by simpa [bundleVal] using h_val_lt1 h1) hge1
        let pool2 := pool1 \ T1
        let B : Fin 3 → Finset (Fin m) := fun i =>
          if i = 0 then {h0} ∪ T0
          else if i = 1 then {h1} ∪ T1
          else {h2} ∪ pool2
        have hB0_eq : B 0 = {h0} ∪ T0 := by simp [B]
        have hB1_eq : B 1 = {h1} ∪ T1 := by simp [B]
        have hB2_eq : B 2 = {h2} ∪ pool2 := by simp [B]
        have hdisjB : ∀ i j : Fin 3, i ≠ j → Disjoint (B i) (B j) := by
          intro i j hij
          have hsub01 : ∀ x, x ∈ B 0 → x ∉ B 1 := by
            intro x hx0 hx1
            rw [hB0_eq] at hx0; rw [hB1_eq] at hx1
            simp only [Finset.mem_union, Finset.mem_singleton] at hx0 hx1
            rcases hx0 with rfl | hxT0
            · rcases hx1 with h | hxT1
              · exact hh01 h
              · exact Finset.disjoint_left.mp hdisj_Hp hh0H (Finset.sdiff_subset (hT1sub hxT1))
            · rcases hx1 with rfl | hxT1
              · exact Finset.disjoint_left.mp hdisj_Hp hh1H (hT0sub hxT0)
              · exact (Finset.mem_sdiff.mp (hT1sub hxT1)).2 hxT0
          have hsub02 : ∀ x, x ∈ B 0 → x ∉ B 2 := by
            intro x hx0 hx2
            rw [hB0_eq] at hx0; rw [hB2_eq] at hx2
            simp only [Finset.mem_union, Finset.mem_singleton, pool2, pool1, Finset.mem_sdiff] at hx0 hx2
            rcases hx0 with rfl | hxT0
            · rcases hx2 with h | ⟨⟨h, _⟩, _⟩
              · exact hh02 h
              · exact Finset.disjoint_left.mp hdisj_Hp hh0H h
            · rcases hx2 with rfl | ⟨⟨_, hnot0⟩, _⟩
              · exact Finset.disjoint_left.mp hdisj_Hp hh2H (hT0sub hxT0)
              · exact hnot0 hxT0
          have hsub12 : ∀ x, x ∈ B 1 → x ∉ B 2 := by
            intro x hx1 hx2
            rw [hB1_eq] at hx1; rw [hB2_eq] at hx2
            simp only [Finset.mem_union, Finset.mem_singleton, pool2, pool1, Finset.mem_sdiff] at hx1 hx2
            rcases hx1 with rfl | hxT1
            · rcases hx2 with h | ⟨⟨h, _⟩, _⟩
              · exact hh12 h
              · exact Finset.disjoint_left.mp hdisj_Hp hh1H h
            · rcases hx2 with rfl | ⟨_, hnot1⟩
              · exact Finset.disjoint_left.mp hdisj_Hp hh2H (Finset.sdiff_subset (hT1sub hxT1))
              · exact hnot1 hxT1
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact Finset.disjoint_left.mpr hsub01
          · exact Finset.disjoint_left.mpr hsub02
          · exact (Finset.disjoint_left.mpr hsub01).symm
          · exact absurd rfl hij
          · exact Finset.disjoint_left.mpr hsub12
          · exact (Finset.disjoint_left.mpr hsub02).symm
          · exact (Finset.disjoint_left.mpr hsub12).symm
          · exact absurd rfl hij
        have hunionB : Finset.univ.biUnion B = M' := by
          ext x
          rw [Finset.mem_biUnion, ← hHp_union, hHeq]
          simp only [Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨i, hi⟩
            fin_cases i
            · change x ∈ B 0 at hi; rw [hB0_eq] at hi
              simp only [Finset.mem_union, Finset.mem_singleton] at hi
              rcases hi with rfl | hx
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr (hT0sub hx)
            · change x ∈ B 1 at hi; rw [hB1_eq] at hi
              simp only [Finset.mem_union, Finset.mem_singleton] at hi
              rcases hi with rfl | hx
              · exact Or.inl (Or.inr (Or.inl rfl))
              · exact Or.inr (Finset.sdiff_subset (hT1sub hx))
            · change x ∈ B 2 at hi; rw [hB2_eq] at hi
              simp only [Finset.mem_union, Finset.mem_singleton, pool2, pool1, Finset.mem_sdiff] at hi
              rcases hi with rfl | ⟨⟨hx, _⟩, _⟩
              · exact Or.inl (Or.inr (Or.inr rfl))
              · exact Or.inr hx
          · rintro ((rfl | rfl | rfl) | hx)
            · exact ⟨0, by rw [hB0_eq]; simp⟩
            · exact ⟨1, by rw [hB1_eq]; simp⟩
            · exact ⟨2, by rw [hB2_eq]; simp⟩
            · by_cases hx0 : x ∈ T0
              · exact ⟨0, by rw [hB0_eq]; simp [hx0]⟩
              · by_cases hx1 : x ∈ T1
                · exact ⟨1, by rw [hB1_eq]; simp [hx1]⟩
                · exact ⟨2, by rw [hB2_eq]; simp [pool2, pool1, hx, hx0, hx1]⟩
        refine ⟨B, hdisjB, hunionB, ?_, ?_⟩
        · intro i
          fin_cases i
          · change (B 0 ∩ H).card = 1
            have : B 0 ∩ H = {h0} := by
              rw [hB0_eq]; ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
              exact ⟨fun ⟨hx, hxH⟩ => hx.elim id (fun h => absurd hxH (Finset.disjoint_right.mp hdisj_Hp (hT0sub h))),
                     fun hx => ⟨Or.inl hx, hx ▸ hh0H⟩⟩
            rw [this]; simp
          · change (B 1 ∩ H).card = 1
            have : B 1 ∩ H = {h1} := by
              rw [hB1_eq]; ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
              exact ⟨fun ⟨hx, hxH⟩ => hx.elim id (fun h => absurd hxH (Finset.disjoint_right.mp hdisj_Hp (Finset.sdiff_subset (hT1sub h)))),
                     fun hx => ⟨Or.inl hx, hx ▸ hh1H⟩⟩
            rw [this]; simp
          · change (B 2 ∩ H).card = 1
            have : B 2 ∩ H = {h2} := by
              rw [hB2_eq]; ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton,
                pool2, pool1, Finset.mem_sdiff]
              exact ⟨fun ⟨hx, hxH⟩ => hx.elim id (fun ⟨⟨h, _⟩, _⟩ => absurd hxH (Finset.disjoint_right.mp hdisj_Hp h)),
                     fun hx => ⟨Or.inl hx, hx ▸ hh2H⟩⟩
            rw [this]; simp
        · intro i
          fin_cases i
          · change 1 ≤ bundleVal (w div).val (B 0); rw [hB0_eq]; exact hB0ge
          · change 1 ≤ bundleVal (w div).val (B 1); rw [hB1_eq]; exact hB1ge
          · change 1 ≤ bundleVal (w div).val (B 2)
            have hsumM : bundleVal (w div).val M' =
                bundleVal (w div).val (B 0) + bundleVal (w div).val (B 1) + bundleVal (w div).val (B 2) := by
              rw [← hunionB]; unfold bundleVal
              rw [Finset.sum_biUnion (fun a _ b _ hab => hdisjB a b hab)]
              have hfin3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
              rw [hfin3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
              ring
            have ht01 : t0 ≠ t1 := fun h => by
              subst h
              exact (Finset.mem_sdiff.mp (hT1sub ht1T1)).2 ht0T0
            have hpair := h_pair_lt1 t0 t1 (hT0sub ht0T0) (Finset.sdiff_subset (hT1sub ht1T1)) ht01
            have hM' := hMval div hdivA; norm_num at hM'
            rw [hB0_eq, hB1_eq] at hsumM
            linarith
    obtain ⟨B, hBdisj, hBunion, hBsb, hBval⟩ := hexB
    -- Step 2: Apply `envy_free_matching` to `A` and `Finset.univ : Finset (Fin r)`!
    let acc : α → Fin r → Prop := fun a j => 1 ≤ bundleVal (w a).val (B j)
    obtain ⟨S, f, hSA, hdivS, hfinj, hfacc, hfnacc⟩ :=
      envy_free_matching A Finset.univ acc div hdivA (fun j _ => hBval j) (by simp [hAcard])
    by_cases hSall : S = A
    · -- Everyone matched!
      refine ⟨fun a => B (f a), ?_, ?_, ?_⟩
      · intro a ha b hb hab
        exact hBdisj _ _ (fun h => hab (hfinj (hSall ▸ ha) (hSall ▸ hb) h))
      · have hf_surj : A.image f = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_image_of_injOn (hSall ▸ hfinj), hAcard]; simp)
        rw [← hBunion, ← hf_surj]; ext g; simp
      · intro a ha; exact (hfacc a (hSall ▸ ha)).2
    · -- Remaining agents `A' := A \ S`, remaining goods `M'' := M' \ S.biUnion (B ∘ f)`
      let A' := A \ S
      let removed := S.biUnion (fun a => B (f a))
      let M'' := M' \ removed
      have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨div, hdivS⟩
      have hA'card : A'.card = r - S.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSA, hAcard]
      have hA'pos : 1 ≤ A'.card := by
        have hlt : S.card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSA, hSall⟩)
        omega
      have hA'lt : A'.card < r := by omega
      have hrem_sub : removed ⊆ M' := by
        rw [← hBunion]
        intro g hg
        rcases Finset.mem_biUnion.mp hg with ⟨a, _, hga⟩
        exact Finset.mem_biUnion.mpr ⟨f a, Finset.mem_univ _, hga⟩
      have hH'' : (M''.filter (fun g : Fin m => g.val < d - 1)).card = A'.card := by
        have hM''H : M''.filter (fun g : Fin m => g.val < d - 1) = H \ (removed ∩ H) := by
          ext g; simp [M'', H]; tauto
        rw [hM''H, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right]
        have hremH : (removed ∩ H).card = S.card := by
          have heq : removed ∩ H = S.biUnion (fun a => B (f a) ∩ H) := by
            ext g; simp only [Finset.mem_inter, Finset.mem_biUnion, removed]
            exact ⟨fun ⟨⟨a, ha, hga⟩, hgH⟩ => ⟨a, ha, hga, hgH⟩, fun ⟨a, ha, hga, hgH⟩ => ⟨⟨a, ha, hga⟩, hgH⟩⟩
          rw [heq, Finset.card_biUnion]
          · simp [hBsb]
          · intro a ha b hb hab
            exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
              (hBdisj _ _ (fun h => hab (hfinj ha hb h)))
        rw [hHcard, hremH, hA'card]
      have hM''val : ∀ a ∈ A', (A'.card : ℝ) + 1 < bundleVal (w a).val M'' := by
        intro a ha
        have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
        have hsum_rem : bundleVal (w a).val removed < (S.card : ℝ) := by
          unfold bundleVal
          rw [Finset.sum_biUnion (fun x hx y hy hxy => hBdisj _ _ (fun h => hxy (hfinj hx hy h)))]
          have hlt : ∀ x ∈ S, bundleVal (w a).val (B (f x)) < 1 :=
            fun x hx => not_le.mp (hfnacc a ha x hx)
          calc ∑ x ∈ S, bundleVal (w a).val (B (f x))
              < ∑ _x ∈ S, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty ⟨div, hdivS⟩ hlt
            _ = (S.card : ℝ) := by simp
        have hsplit : bundleVal (w a).val M' = bundleVal (w a).val M'' + bundleVal (w a).val removed := by
          unfold bundleVal
          rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hrem_sub]
        have h1 := hMval a haA
        have hcard_cast : (r : ℝ) = (A'.card : ℝ) + (S.card : ℝ) := by
          have : r = A'.card + S.card := by omega
          exact_mod_cast this
        linarith
      obtain ⟨alloc', hdisj', hunion', hval'⟩ :=
        ih A'.card hA'lt hA'pos (by omega) A' M'' rfl hH'' hM''val
      let alloc : α → Finset (Fin m) := fun a => if a ∈ S then B (f a) else alloc' a
      refine ⟨alloc, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
        · simp only [alloc, haS, hbS, ↓reduceIte]
          exact hBdisj _ _ (fun h => hab (hfinj haS hbS h))
        · simp only [alloc, haS, hbS, ↓reduceIte]
          have hbA' : b ∈ A' := Finset.mem_sdiff.mpr ⟨hb, hbS⟩
          have hsub_a : B (f a) ⊆ removed := Finset.subset_biUnion_of_mem (fun x => B (f x)) haS
          have hsub_b : alloc' b ⊆ M'' := by
            rw [← hunion']; exact Finset.subset_biUnion_of_mem _ hbA'
          exact Disjoint.mono hsub_a hsub_b Finset.disjoint_sdiff
        · simp only [alloc, haS, hbS, ↓reduceIte]
          have haA' : a ∈ A' := Finset.mem_sdiff.mpr ⟨ha, haS⟩
          have hsub_a : alloc' a ⊆ M'' := by
            rw [← hunion']; exact Finset.subset_biUnion_of_mem _ haA'
          have hsub_b : B (f b) ⊆ removed := Finset.subset_biUnion_of_mem (fun x => B (f x)) hbS
          exact Disjoint.mono hsub_a hsub_b Finset.disjoint_sdiff.symm
        · simp only [alloc, haS, hbS, ↓reduceIte]
          exact hdisj' a (Finset.mem_sdiff.mpr ⟨ha, haS⟩) b (Finset.mem_sdiff.mpr ⟨hb, hbS⟩) hab
      · ext g
        simp only [Finset.mem_biUnion, alloc]
        constructor
        · rintro ⟨a, ha, hga⟩
          by_cases haS : a ∈ S
          · simp only [haS, ↓reduceIte] at hga
            exact hrem_sub (Finset.mem_biUnion.mpr ⟨a, haS, hga⟩)
          · simp only [haS, ↓reduceIte] at hga
            have hM''g : g ∈ M'' := by
              rw [← hunion']; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha, haS⟩, hga⟩
            exact (Finset.mem_sdiff.mp hM''g).1
        · intro hgM'
          by_cases hgr : g ∈ removed
          · rcases Finset.mem_biUnion.mp hgr with ⟨a, haS, hga⟩
            exact ⟨a, hSA haS, by simp [haS, hga]⟩
          · have hgM'' : g ∈ M'' := Finset.mem_sdiff.mpr ⟨hgM', hgr⟩
            rw [← hunion'] at hgM''
            rcases Finset.mem_biUnion.mp hgM'' with ⟨a, haA', hga⟩
            have haA := (Finset.mem_sdiff.mp haA').1
            have haS := (Finset.mem_sdiff.mp haA').2
            exact ⟨a, haA, by simp [haS, hga]⟩
      · intro a ha
        by_cases haS : a ∈ S
        · simp only [alloc, haS, ↓reduceIte]; exact (hfacc a haS).2
        · simp only [alloc, haS, ↓reduceIte]; exact hval' a (Finset.mem_sdiff.mpr ⟨ha, haS⟩)

/-! ## General `lptCapped` Machinery (shared by `(4, 5)` and `(5, 6)`) -/

/-- One step of `lptCapped`: insert `j` into a minimum-value active (`< 1`) bundle,
    or into bundle `0` if all bundles are already `≥ 1`. -/
noncomputable def lptStep {m k : ℕ} (hk : 0 < k) (v : Fin m → ℝ)
    (B : Fin k → Finset (Fin m)) (j : Fin m) : Fin k → Finset (Fin m) :=
  let active := Finset.univ.filter (fun r : Fin k => bundleVal v (B r) < 1)
  if h : active.Nonempty then
    let r := (Finset.exists_min_image active (fun r => bundleVal v (B r)) h).choose
    Function.update B r (insert j (B r))
  else
    Function.update B ⟨0, hk⟩ (insert j (B ⟨0, hk⟩))

/-- Sequential execution of `lptStep` for items `start, start + 1, ..., n - 1`. -/
noncomputable def lptRun {m k : ℕ} (hk : 0 < k) (v : Fin m → ℝ)
    (init : Fin k → Finset (Fin m)) (start : ℕ) : (n : ℕ) → n ≤ m → (Fin k → Finset (Fin m))
  | 0, _ => init
  | n + 1, h =>
    let prev := lptRun hk v init start n (Nat.le_of_succ_le h)
    if start ≤ n then
      lptStep hk v prev ⟨n, h⟩
    else
      prev

/-- Chosen bundle index at step `n` (`start ≤ n < m`). -/
noncomputable def lptChoice {m k : ℕ} (hk : 0 < k) (v : Fin m → ℝ)
    (init : Fin k → Finset (Fin m)) (start : ℕ) (n : ℕ) (hn : n < m) : Fin k :=
  let prev := lptRun hk v init start n (Nat.le_of_lt hn)
  let active := Finset.univ.filter (fun r : Fin k => bundleVal v (prev r) < 1)
  if h : active.Nonempty then
    (Finset.exists_min_image active (fun r => bundleVal v (prev r)) h).choose
  else
    ⟨0, hk⟩

lemma lptRun_succ_ge {m k : ℕ} (hk : 0 < k) (v : Fin m → ℝ)
    (init : Fin k → Finset (Fin m)) (start n : ℕ) (hsn : start ≤ n) (hn : n < m) :
    lptRun hk v init start (n + 1) hn =
      Function.update (lptRun hk v init start n (Nat.le_of_lt hn))
        (lptChoice hk v init start n hn)
        (insert ⟨n, hn⟩ (lptRun hk v init start n (Nat.le_of_lt hn) (lptChoice hk v init start n hn))) := by
  simp only [lptRun, hsn, ↓reduceIte, lptStep, lptChoice]
  split_ifs <;> rfl

lemma lptRun_le_start {m k : ℕ} (hk : 0 < k) (v : Fin m → ℝ)
    (init : Fin k → Finset (Fin m)) (start n : ℕ) (hns : n ≤ start) (hn : n ≤ m) :
    lptRun hk v init start n hn = init := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lptRun, show ¬(start ≤ n) by omega, ↓reduceIte]
    exact ih (by omega) (by omega)

lemma lptRun_mono {m k : ℕ} (hk : 0 < k) (v : Fin m → ℝ)
    (init : Fin k → Finset (Fin m)) (start t1 t2 : ℕ) (h12 : t1 ≤ t2) (h2 : t2 ≤ m) (r : Fin k) :
    lptRun hk v init start t1 (h12.trans h2) r ⊆ lptRun hk v init start t2 h2 r := by
  induction t2 with
  | zero =>
    have : t1 = 0 := by omega
    subst this; exact Subset.rfl
  | succ n ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact Subset.rfl
    · have h1n : t1 ≤ n := Nat.lt_succ_iff.mp hlt
      have hsub := ih h1n (Nat.le_of_succ_le h2)
      by_cases hsn : start ≤ n
      · rw [lptRun_succ_ge hk v init start n hsn h2]
        by_cases hr : r = lptChoice hk v init start n h2
        · subst hr; simp only [Function.update_self]
          exact hsub.trans (Finset.subset_insert _ _)
        · simpa [Function.update_of_ne hr] using hsub
      · simp only [lptRun, hsn, ↓reduceIte]; exact hsub

lemma lptRun_val_mono {m k : ℕ} (hk : 0 < k) (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g)
    (init : Fin k → Finset (Fin m)) (start t1 t2 : ℕ) (h12 : t1 ≤ t2) (h2 : t2 ≤ m) (r : Fin k) :
    bundleVal v (lptRun hk v init start t1 (h12.trans h2) r) ≤
      bundleVal v (lptRun hk v init start t2 h2 r) :=
  Finset.sum_le_sum_of_subset_of_nonneg (lptRun_mono hk v init start t1 t2 h12 h2 r)
    (fun g _ _ => hv g)

lemma lptRun_partition_prefix {m k : ℕ} (hk : 0 < k) (v : Fin m → ℝ)
    (init : Fin k → Finset (Fin m)) (start : ℕ) (hstart : start ≤ m)
    (hinit_disj : ∀ i j, i ≠ j → Disjoint (init i) (init j))
    (hinit_cov : Finset.univ.biUnion init = Finset.univ.filter (fun g : Fin m => g.val < start)) :
    ∀ (t : ℕ) (ht : t ≤ m), start ≤ t →
      (∀ i j, i ≠ j → Disjoint (lptRun hk v init start t ht i) (lptRun hk v init start t ht j)) ∧
      Finset.univ.biUnion (lptRun hk v init start t ht) = Finset.univ.filter (fun g : Fin m => g.val < t) := by
  intro t
  induction t with
  | zero =>
    intro ht hst
    have hs0 : start = 0 := by omega
    subst hs0; exact ⟨hinit_disj, hinit_cov⟩
  | succ n ih =>
    intro ht hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · rw [lptRun_le_start hk v init (n + 1) (n + 1) le_rfl ht]
      exact ⟨hinit_disj, hinit_cov⟩
    · have hsn : start ≤ n := Nat.lt_succ_iff.mp hlt
      obtain ⟨hdisj, hcov⟩ := ih (Nat.le_of_succ_le ht) hsn
      let prev := lptRun hk v init start n (Nat.le_of_lt ht)
      let c := lptChoice hk v init start n ht
      rw [lptRun_succ_ge hk v init start n hsn ht]
      change (∀ i j, i ≠ j → Disjoint (Function.update prev c (insert ⟨n, ht⟩ (prev c)) i) (Function.update prev c (insert ⟨n, ht⟩ (prev c)) j)) ∧
        Finset.univ.biUnion (Function.update prev c (insert ⟨n, ht⟩ (prev c))) = Finset.univ.filter (fun g : Fin m => g.val < n + 1)
      have hnot_in : ∀ i, (⟨n, ht⟩ : Fin m) ∉ prev i := by
        intro i hmem
        have : (⟨n, ht⟩ : Fin m) ∈ Finset.univ.biUnion prev := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩
        rw [hcov] at this
        simp at this
      constructor
      · intro i j hij
        by_cases hi : i = c
        · subst hi
          simp only [Function.update_self, Function.update_of_ne hij.symm]
          exact Finset.disjoint_insert_left.mpr ⟨hnot_in j, hdisj c j hij⟩
        · by_cases hj : j = c
          · subst hj
            simp only [Function.update_self, Function.update_of_ne hi]
            exact Finset.disjoint_insert_right.mpr ⟨hnot_in i, hdisj i c hij⟩
          · simp only [Function.update_of_ne hi, Function.update_of_ne hj]
            exact hdisj i j hij
      · ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hic : i = c
          · subst hic
            simp only [Function.update_self, Finset.mem_insert] at hi
            rcases hi with rfl | hprev
            · exact Nat.lt_succ_self n
            · have : g ∈ Finset.univ.biUnion prev := Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hprev⟩
              rw [hcov] at this; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact Nat.lt_succ_of_lt this
          · simp only [Function.update_of_ne hic] at hi
            have : g ∈ Finset.univ.biUnion prev := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
            rw [hcov] at this; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact Nat.lt_succ_of_lt this
        · intro hg
          rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hlt' | heq
          · have : g ∈ Finset.univ.biUnion prev := by rw [hcov]; simp [hlt']
            rcases Finset.mem_biUnion.mp this with ⟨i, _, hgi⟩
            refine ⟨i, ?_⟩
            by_cases hic : i = c
            · subst hic; simp [hgi]
            · simp [Function.update_of_ne hic, hgi]
          · have hgeq : g = ⟨n, ht⟩ := Fin.ext heq
            subst hgeq
            exact ⟨c, by simp⟩

lemma lptRun_isPartition {m k : ℕ} (hk : 0 < k) (v : Fin m → ℝ)
    (init : Fin k → Finset (Fin m)) (start : ℕ) (hstart : start ≤ m)
    (hinit_disj : ∀ i j, i ≠ j → Disjoint (init i) (init j))
    (hinit_cov : Finset.univ.biUnion init = Finset.univ.filter (fun g : Fin m => g.val < start)) :
    IsPartition k (lptRun hk v init start m le_rfl) := by
  obtain ⟨hdisj, hcov⟩ := lptRun_partition_prefix hk v init start hstart hinit_disj hinit_cov m le_rfl hstart
  refine ⟨hdisj, ?_⟩
  rw [hcov]
  ext g; simp [g.isLt]

lemma lptChoice_spec {m k : ℕ} (hk : 0 < k) (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g)
    (init : Fin k → Finset (Fin m)) (start n : ℕ) (hn : n < m)
    (u : Fin k) (hu : bundleVal v (lptRun hk v init start m le_rfl u) < 1) :
    let prev := lptRun hk v init start n (Nat.le_of_lt hn)
    let c := lptChoice hk v init start n hn
    bundleVal v (prev c) < 1 ∧
      ∀ a : Fin k, bundleVal v (prev a) < 1 → bundleVal v (prev c) ≤ bundleVal v (prev a) := by
  intro prev c
  have hu_prev : bundleVal v (prev u) < 1 :=
    lt_of_le_of_lt (lptRun_val_mono hk v hv init start n m (Nat.le_of_lt hn) le_rfl u) hu
  let active := Finset.univ.filter (fun r : Fin k => bundleVal v (prev r) < 1)
  have hact : active.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_prev⟩⟩
  have hc_eq : c = (Finset.exists_min_image active (fun r => bundleVal v (prev r)) hact).choose := by
    dsimp only [c]; unfold lptChoice; rw [dif_pos hact]
  have hspec := (Finset.exists_min_image active (fun r => bundleVal v (prev r)) hact).choose_spec
  rw [← hc_eq] at hspec
  refine ⟨(Finset.mem_filter.mp hspec.1).2, fun a ha => ?_⟩
  exact hspec.2 a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)

/-- Every newly finished bundle `r` (started `< 1`, ended `≥ 1`) has a unique trigger step `t`
    (`start ≤ t < m`) after which `r` receives no more items. -/
lemma lptRun_exists_trigger {m k : ℕ} (hk : 0 < k) (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g)
    (init : Fin k → Finset (Fin m)) (start : ℕ) (hstart : start ≤ m)
    (u : Fin k) (hu : bundleVal v (lptRun hk v init start m le_rfl u) < 1)
    (r : Fin k) (hr_init : bundleVal v (init r) < 1)
    (hr_end : 1 ≤ bundleVal v (lptRun hk v init start m le_rfl r)) :
    ∃ (t : ℕ) (ht : t < m), start ≤ t ∧
      lptChoice hk v init start t ht = r ∧
      bundleVal v (lptRun hk v init start t (Nat.le_of_lt ht) r) < 1 ∧
      1 ≤ bundleVal v (lptRun hk v init start (t + 1) ht r) ∧
      lptRun hk v init start m le_rfl r = lptRun hk v init start (t + 1) ht r := by
  -- Find the smallest `s ≤ m` with `1 ≤ bundleVal v (B s r)`.
  let S := (Finset.range (m + 1)).filter (fun s =>
    if h : s ≤ m then 1 ≤ bundleVal v (lptRun hk v init start s h r) else False)
  have hSne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self m), by simp [hr_end]⟩⟩
  obtain ⟨s, hsS, hsmin⟩ := Finset.exists_min_image S id hSne
  have hs_le : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hsS).1)
  have hs_ge1 : 1 ≤ bundleVal v (lptRun hk v init start s hs_le r) := by
    have := (Finset.mem_filter.mp hsS).2
    simpa [hs_le] using this
  have hs_gt : start < s := by
    by_contra hle
    push_neg at hle
    rw [lptRun_le_start hk v init start s hle hs_le] at hs_ge1
    linarith
  let t := s - 1
  have ht_lt : t < m := by omega
  have hst : start ≤ t := by omega
  have hs_eq : t + 1 = s := by omega
  have ht_lt1 : bundleVal v (lptRun hk v init start t (Nat.le_of_lt ht_lt) r) < 1 := by
    by_contra hge
    push_neg at hge
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [Nat.le_of_lt ht_lt, hge]⟩
    have := hsmin t htS
    dsimp at this
    omega
  have hstep_ge1 : 1 ≤ bundleVal v (lptRun hk v init start (t + 1) ht_lt r) := by
    simpa [hs_eq] using hs_ge1
  have hchoice : lptChoice hk v init start t ht_lt = r := by
    by_contra hne
    have heq : lptRun hk v init start (t + 1) ht_lt r = lptRun hk v init start t (Nat.le_of_lt ht_lt) r := by
      rw [lptRun_succ_ge hk v init start t hst ht_lt, Function.update_of_ne (Ne.symm hne)]
    rw [heq] at hstep_ge1
    linarith
  have hconst : ∀ q (hq : q ≤ m), t + 1 ≤ q →
      lptRun hk v init start q hq r = lptRun hk v init start (t + 1) ht_lt r := by
    intro q
    induction q with
    | zero => intro _ h0; omega
    | succ q ih =>
      intro hq hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have : q = t := by omega
        subst this; rfl
      · have hprev := ih (Nat.le_of_succ_le hq) (Nat.lt_succ_iff.mp hlt)
        have hsq : start ≤ q := by omega
        rw [lptRun_succ_ge hk v init start q hsq hq]
        have hcne : r ≠ lptChoice hk v init start q hq := by
          intro heq
          have hc_lt := (lptChoice_spec hk v hv init start q hq u hu).1
          rw [← heq, hprev] at hc_lt
          linarith
        rw [Function.update_of_ne hcne, hprev]
  exact ⟨t, ht_lt, hst, hchoice, ht_lt1, hstep_ge1, hconst m le_rfl ht_lt⟩

/-! ## Base Cases: `(1, 2)`, `(2, 3)`, `(3, 4)`, and `(4, 5)` -/

/-- `1`-out-of-`2` MMS for 1 agent. -/
theorem mms_1_of_2 {M : Type*} [Fintype M] [DecidableEq M]
    (v : Fin 1 → M → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A : Fin 1 → Finset M, IsPartition 1 A ∧
      ∀ i : Fin 1, mms (v i) 2 (by decide) ≤ bundleVal (v i) (A i) := by
  refine ⟨fun _ => Finset.univ, ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, by simp⟩, fun i => ?_⟩
  obtain ⟨P, _, hPval⟩ := exists_mms_partition (v i) 2 (by decide)
  exact (hPval 0).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun g _ _ => hv i g))

/-- `1`-out-of-`3` MMS for 2 agents (Lone Divider). -/
theorem mms_2_of_3 {M : Type*} [Fintype M] [DecidableEq M]
    (v : Fin 2 → M → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A : Fin 2 → Finset M, IsPartition 2 A ∧
      ∀ i : Fin 2, mms (v i) 3 (by decide) ≤ bundleVal (v i) (A i) := by
  obtain ⟨P, hPpart, hPval⟩ := exists_mms_partition (v 0) 3 (by decide)
  obtain ⟨Q, hQpart, hQval⟩ := exists_mms_partition (v 1) 3 (by decide)
  have hsum1 : 3 * mms (v 1) 3 (by decide) ≤ ∑ j : Fin 3, bundleVal (v 1) (P j) := by
    rw [sum_partition_eq_univ (v 1) hPpart, ← sum_partition_eq_univ (v 1) hQpart]
    calc 3 * mms (v 1) 3 (by decide) = ∑ _j : Fin 3, mms (v 1) 3 (by decide) := by simp
      _ ≤ ∑ j : Fin 3, bundleVal (v 1) (Q j) := Finset.sum_le_sum (fun j _ => hQval j)
  have hex : ∃ j : Fin 3, mms (v 1) 3 (by decide) ≤ bundleVal (v 1) (P j) := by
    by_contra hall; push_neg at hall
    have : ∑ j : Fin 3, bundleVal (v 1) (P j) < ∑ _j : Fin 3, mms (v 1) 3 (by decide) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hall j)
    simp at this; linarith
  obtain ⟨j0, hj0⟩ := hex
  let A : Fin 2 → Finset M := fun i => if i = 0 then Finset.univ \ P j0 else P j0
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · simp only [A, ↓reduceIte, Fin.isValue, one_ne_zero]; exact Finset.sdiff_disjoint
    · simp only [A, ↓reduceIte, Fin.isValue, one_ne_zero]; exact Finset.disjoint_sdiff
    · exact absurd rfl hab
  · ext g; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two, A,
      ↓reduceIte, Fin.isValue, one_ne_zero, Finset.mem_sdiff, iff_true]; tauto
  · intro i
    fin_cases i
    · simp only [A, ↓reduceIte]
      -- Pick any `j1 ≠ j0`; `P j1 ⊆ univ \ P j0`
      let j1 : Fin 3 := if j0 = 0 then 1 else 0
      have hj10 : j1 ≠ j0 := by fin_cases j0 <;> simp [j1]
      have hsub : P j1 ⊆ Finset.univ \ P j0 := by
        intro g hg
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, Finset.disjoint_left.mp (hPpart.1 j1 j0 hj10) hg⟩
      exact (hPval j1).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => hv 0 g))
    · simpa [A] using hj0

/-- `1`-out-of-`4` MMS for 3 agents (R1 + envy-free matching on 4 unit cells + 1 greedy fill). -/
theorem mms_3_of_4 {M : Type*} [Fintype M] [DecidableEq M]
    (v : Fin 3 → M → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A : Fin 3 → Finset M, IsPartition 3 A ∧
      ∀ i : Fin 3, mms (v i) 4 (by decide) ≤ bundleVal (v i) (A i) := by
  refine reduce_to_ordered_unit_witness (by decide) (by decide) (fun m w => ?_) v hv
  have hm : 0 < m := by
    by_contra hm0; push_neg at hm0
    have h0 : m = 0 := by omega
    subst h0
    have := (w 0).total_val
    simp at this
  by_cases hR1 : ∃ i : Fin 3, 1 ≤ (w i).val ⟨0, hm⟩
  · obtain ⟨i0, hi0⟩ := hR1
    refine reduce_one_agent (by decide) mms_2_of_3 w i0 {⟨0, hm⟩} (by simpa [bundleVal] using hi0) ?_
    intro j _
    have h := (w j).mms_sdiff_singleton_ge_one (by decide) ⟨0, hm⟩
    exact h.trans (mms_le_of_subtype_iff (fun _ => by simp) (w j).val 3 (by decide))
  · push_neg at hR1
    have hlt1 : ∀ i g, (w i).val g < 1 := fun i g =>
      lt_of_le_of_lt ((w i).antitone (Nat.zero_le g.val)) (hR1 i)
    -- Apply `envy_free_matching` to `Fin 3` and the 4 cells of `w 0`!
    let acc : Fin 3 → Fin 4 → Prop := fun a j => 1 ≤ bundleVal (w a).val ((w 0).cell j)
    obtain ⟨S, f, _, h0S, hfinj, hfacc, hfnacc⟩ :=
      envy_free_matching Finset.univ Finset.univ acc (0 : Fin 3) (Finset.mem_univ 0)
        (fun j _ => by simp [acc, (w 0).cell_val j]) (by decide)
    have hScard_ge : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
    have hScard_le : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    let matched := S.biUnion (fun a => (w 0).cell (f a))
    let rem := Finset.univ \ matched
    rcases (by omega : S.card = 3 ∨ S.card = 2 ∨ S.card = 1) with h3 | h2 | h1
    · -- All 3 agents matched! Dump leftover cell into agent 0's bundle.
      have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h3)
      let A : Fin 3 → Finset (Fin m) := fun i =>
        if i = 0 then (w 0).cell (f 0) ∪ rem else (w 0).cell (f i)
      refine ⟨A, ⟨?_, ?_⟩, ?_⟩
      · intro a b hab
        have hdisj_ab : Disjoint ((w 0).cell (f a)) ((w 0).cell (f b)) :=
          (w 0).cell_part.1 _ _ (fun h => hab (hfinj (hSuniv ▸ Finset.mem_univ a) (hSuniv ▸ Finset.mem_univ b) h))
        by_cases ha : a = 0
        · subst ha
          simp only [A, ↓reduceIte, hab.symm]
          refine Finset.disjoint_union_left.mpr ⟨hdisj_ab, ?_⟩
          exact Disjoint.mono_right (Finset.subset_biUnion_of_mem (fun x => (w 0).cell (f x)) (hSuniv ▸ Finset.mem_univ b)) Finset.sdiff_disjoint
        · by_cases hb : b = 0
          · subst hb
            simp only [A, ↓reduceIte, ha]
            refine Finset.disjoint_union_right.mpr ⟨hdisj_ab, ?_⟩
            exact Disjoint.mono_left (Finset.subset_biUnion_of_mem (fun x => (w 0).cell (f x)) (hSuniv ▸ Finset.mem_univ a)) Finset.disjoint_sdiff
          · simp only [A, ha, hb, ↓reduceIte]; exact hdisj_ab
      · ext g; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, A]
        by_cases hgm : g ∈ matched
        · rcases Finset.mem_biUnion.mp hgm with ⟨i, _, hgi⟩
          by_cases hi : i = 0
          · subst hi; exact ⟨0, by simp [hgi]⟩
          · exact ⟨i, by simp [hi, hgi]⟩
        · exact ⟨0, by simp [rem, hgm]⟩
      · intro i
        by_cases hi : i = 0
        · subst hi; simp only [A, ↓reduceIte]
          exact (hfacc 0 h0S).2.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun g _ _ => (w 0).nonneg g))
        · simp only [A, hi, ↓reduceIte]; exact (hfacc i (hSuniv ▸ Finset.mem_univ i)).2
    · -- 2 agents matched, 1 agent `a` remains and gets `rem` (value `> 4 - 2 = 2 ≥ 1`)
      have hcard_sdiff : (Finset.univ \ S).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]; simp [h2]
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
      have ha_mem : a ∈ Finset.univ \ S := by rw [ha_eq]; simp
      have haS : a ∉ S := (Finset.mem_sdiff.mp ha_mem).2
      let A : Fin 3 → Finset (Fin m) := fun i => if i ∈ S then (w 0).cell (f i) else rem
      refine ⟨A, ⟨?_, ?_⟩, ?_⟩
      · intro x y hxy
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · simp only [A, hx, hy, ↓reduceIte]
          exact (w 0).cell_part.1 _ _ (fun h => hxy (hfinj hx hy h))
        · simp only [A, hx, hy, ↓reduceIte]
          exact Disjoint.mono_left (Finset.subset_biUnion_of_mem (fun z => (w 0).cell (f z)) hx) Finset.disjoint_sdiff
        · simp only [A, hx, hy, ↓reduceIte]
          exact Disjoint.mono_right (Finset.subset_biUnion_of_mem (fun z => (w 0).cell (f z)) hy) Finset.sdiff_disjoint
        · exfalso
          have hx' : x = a := Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
          have hy' : y = a := Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩)
          exact hxy (hx'.trans hy'.symm)
      · ext g; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, A]
        by_cases hgm : g ∈ matched
        · rcases Finset.mem_biUnion.mp hgm with ⟨i, hiS, hgi⟩
          exact ⟨i, by simp [hiS, hgi]⟩
        · exact ⟨a, by simp [haS, rem, hgm]⟩
      · intro i
        by_cases hi : i ∈ S
        · simp only [A, hi, ↓reduceIte]; exact (hfacc i hi).2
        · simp only [A, hi, ↓reduceIte]
          have hi_mem : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
          have hsum_m : bundleVal (w i).val matched < 2 := by
            unfold bundleVal
            rw [Finset.sum_biUnion (fun x hx y hy hxy => (w 0).cell_part.1 _ _ (fun h => hxy (hfinj hx hy h)))]
            calc ∑ x ∈ S, bundleVal (w i).val ((w 0).cell (f x))
                < ∑ _x ∈ S, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty ⟨0, h0S⟩ (fun x hx => not_le.mp (hfnacc i hi_mem x hx))
              _ = 2 := by simp [h2]
          have htot : bundleVal (w i).val rem + bundleVal (w i).val matched = 4 := by
            unfold bundleVal
            rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
            simpa using (w i).total_val
          linarith
    · -- 1 agent (`0`) matched, 2 agents `a1, a2` remain, each values `rem` strictly above `3`!
      have hS0 : S = {0} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        have : (0 : Fin 3) = x := Finset.mem_singleton.mp (hx ▸ h0S)
        exact this ▸ hx
      have hcard_sdiff : (Finset.univ \ S).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]; simp [h1]
      obtain ⟨a1, a2, ha12, hrest_eq⟩ := Finset.card_eq_two.mp hcard_sdiff
      have ha1_mem : a1 ∈ Finset.univ \ S := by rw [hrest_eq]; simp
      have ha2_mem : a2 ∈ Finset.univ \ S := by rw [hrest_eq]; simp
      have hrem_gt3 : ∀ i ∈ Finset.univ \ S, (3 : ℝ) < bundleVal (w i).val rem := by
        intro i hi
        have hlt : bundleVal (w i).val matched < 1 := by
          have : matched = (w 0).cell (f 0) := by simp [matched, hS0]
          rw [this]; exact not_le.mp (hfnacc i hi 0 h0S)
        have htot : bundleVal (w i).val rem + bundleVal (w i).val matched = 4 := by
          unfold bundleVal
          rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
          simpa using (w i).total_val
        linarith
      -- Minimal fill `T ⊆ rem` for `a1` until `≥ 1` (so `< 1 + v t < 2`, leaving `> 1` for `a1`)!
      obtain ⟨T, t, hTsub, _, hTge, hTlt⟩ :=
        exists_minimal_fill (w a1).val ∅ rem (Finset.disjoint_empty_left _)
          (by simp [bundleVal]) (by simpa using le_of_lt (lt_trans (by norm_num) (hrem_gt3 a1 ha1_mem)))
      simp only [Finset.empty_union] at hTge hTlt
      have hremT_a1 : 1 ≤ bundleVal (w a1).val (rem \ T) := by
        have hsplit : bundleVal (w a1).val rem = bundleVal (w a1).val (rem \ T) + bundleVal (w a1).val T := by
          unfold bundleVal
          rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hTsub]
        linarith [hrem_gt3 a1 ha1_mem, hTlt, hlt1 a1 t]
      by_cases ha2T : 1 ≤ bundleVal (w a2).val T
      · -- Give `T` to `a2`, `rem \ T` to `a1`, `matched` to `0`!
        let A : Fin 3 → Finset (Fin m) := fun i =>
          if i = 0 then matched else if i = a2 then T else rem \ T
        have ha1_ne0 : a1 ≠ 0 := fun h => by subst h; exact (Finset.mem_sdiff.mp ha1_mem).2 h0S
        have ha2_ne0 : a2 ≠ 0 := fun h => by subst h; exact (Finset.mem_sdiff.mp ha2_mem).2 h0S
        refine ⟨A, ⟨?_, ?_⟩, ?_⟩
        · intro x y hxy
          have hx_cases : x = 0 ∨ x = a1 ∨ x = a2 := by
            by_cases hx0 : x = 0
            · exact Or.inl hx0
            · have : x ∈ ({a1, a2} : Finset (Fin 3)) := by
                rw [← hrest_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hS0, hx0]⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact Or.inr this
          have hy_cases : y = 0 ∨ y = a1 ∨ y = a2 := by
            by_cases hy0 : y = 0
            · exact Or.inl hy0
            · have : y ∈ ({a1, a2} : Finset (Fin 3)) := by
                rw [← hrest_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hS0, hy0]⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact Or.inr this
          rcases hx_cases with rfl | rfl | rfl <;> rcases hy_cases with rfl | rfl | rfl
          · exact absurd rfl hxy
          · simp only [A, ↓reduceIte, ha1_ne0, ha12]
            exact Disjoint.mono_right (Finset.sdiff_subset.trans Subset.rfl) Finset.disjoint_sdiff
          · simp only [A, ↓reduceIte, ha2_ne0]
            exact Disjoint.mono_right hTsub Finset.disjoint_sdiff
          · simp only [A, ↓reduceIte, ha1_ne0, ha12]
            exact Disjoint.mono_left (Finset.sdiff_subset.trans Subset.rfl) Finset.sdiff_disjoint
          · exact absurd rfl hxy
          · simp only [A, ↓reduceIte, ha1_ne0, ha2_ne0, ha12]
            exact Finset.sdiff_disjoint
          · simp only [A, ↓reduceIte, ha2_ne0]
            exact Disjoint.mono_left hTsub Finset.sdiff_disjoint
          · simp only [A, ↓reduceIte, ha1_ne0, ha2_ne0, ha12]
            exact Finset.disjoint_sdiff
          · exact absurd rfl hxy
        · ext g; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, A]
          by_cases hgm : g ∈ matched
          · exact ⟨0, by simp [hgm]⟩
          · by_cases hgT : g ∈ T
            · exact ⟨a2, by simp [ha2_ne0, hgT]⟩
            · exact ⟨a1, by simp [ha1_ne0, ha12, rem, hgm, hgT]⟩
        · intro i
          by_cases hi0 : i = 0
          · subst hi0; simp only [A, ↓reduceIte, matched, hS0, Finset.singleton_biUnion]; exact (hfacc 0 h0S).2
          · by_cases hi2 : i = a2
            · subst hi2; simp only [A, ha2_ne0, ↓reduceIte]; exact ha2T
            · have hi1 : i = a1 := by
                have : i ∈ ({a1, a2} : Finset (Fin 3)) := by
                  rw [← hrest_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by simp [hS0, hi0]⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                exact this.resolve_right hi2
              subst hi1; simp only [A, ha1_ne0, ha12, ↓reduceIte]; exact hremT_a1
      · -- `a2` values `T < 1`, so `a2` values `rem \ T > 3 - 1 = 2 ≥ 1`! Give `T` to `a1`, `rem \ T` to `a2`!
        push_neg at ha2T
        have hremT_a2 : 1 ≤ bundleVal (w a2).val (rem \ T) := by
          have hsplit : bundleVal (w a2).val rem = bundleVal (w a2).val (rem \ T) + bundleVal (w a2).val T := by
            unfold bundleVal
            rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hTsub]
          linarith [hrem_gt3 a2 ha2_mem, ha2T]
        let A : Fin 3 → Finset (Fin m) := fun i =>
          if i = 0 then matched else if i = a1 then T else rem \ T
        have ha1_ne0 : a1 ≠ 0 := fun h => by subst h; exact (Finset.mem_sdiff.mp ha1_mem).2 h0S
        have ha2_ne0 : a2 ≠ 0 := fun h => by subst h; exact (Finset.mem_sdiff.mp ha2_mem).2 h0S
        refine ⟨A, ⟨?_, ?_⟩, ?_⟩
        · intro x y hxy
          have hx_cases : x = 0 ∨ x = a1 ∨ x = a2 := by
            by_cases hx0 : x = 0
            · exact Or.inl hx0
            · have : x ∈ ({a1, a2} : Finset (Fin 3)) := by
                rw [← hrest_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hS0, hx0]⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact Or.inr this
          have hy_cases : y = 0 ∨ y = a1 ∨ y = a2 := by
            by_cases hy0 : y = 0
            · exact Or.inl hy0
            · have : y ∈ ({a1, a2} : Finset (Fin 3)) := by
                rw [← hrest_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hS0, hy0]⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact Or.inr this
          rcases hx_cases with rfl | rfl | rfl <;> rcases hy_cases with rfl | rfl | rfl
          · exact absurd rfl hxy
          · simp only [A, ↓reduceIte, ha1_ne0]
            exact Disjoint.mono_right hTsub Finset.disjoint_sdiff
          · simp only [A, ↓reduceIte, ha2_ne0, ha12.symm]
            exact Disjoint.mono_right Finset.sdiff_subset Finset.disjoint_sdiff
          · simp only [A, ↓reduceIte, ha1_ne0]
            exact Disjoint.mono_left hTsub Finset.sdiff_disjoint
          · exact absurd rfl hxy
          · simp only [A, ↓reduceIte, ha1_ne0, ha2_ne0, ha12.symm]
            exact Finset.disjoint_sdiff
          · simp only [A, ↓reduceIte, ha2_ne0, ha12.symm]
            exact Disjoint.mono_left Finset.sdiff_subset Finset.sdiff_disjoint
          · simp only [A, ↓reduceIte, ha1_ne0, ha2_ne0, ha12.symm]
            exact Finset.sdiff_disjoint
          · exact absurd rfl hxy
        · ext g; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, A]
          by_cases hgm : g ∈ matched
          · exact ⟨0, by simp [hgm]⟩
          · by_cases hgT : g ∈ T
            · exact ⟨a1, by simp [ha1_ne0, hgT]⟩
            · exact ⟨a2, by simp [ha2_ne0, ha12.symm, rem, hgm, hgT]⟩
        · intro i
          by_cases hi0 : i = 0
          · subst hi0; simp only [A, ↓reduceIte, matched, hS0, Finset.singleton_biUnion]; exact (hfacc 0 h0S).2
          · by_cases hi1 : i = a1
            · subst hi1; simp only [A, ha1_ne0, ↓reduceIte]; exact hTge
            · have hi2 : i = a2 := by
                have : i ∈ ({a1, a2} : Finset (Fin 3)) := by
                  rw [← hrest_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by simp [hS0, hi0]⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                exact this.resolve_left hi1
              subst hi2; simp only [A, ha2_ne0, ha12.symm, ↓reduceIte]; exact hremT_a2

/-- **LPT-C1 Lemma (general)**:
    If `w : UnitWitness m d`, `0 < n ≤ m`, and under `lptRun` with unique unfinished bundle `u`
    every item `j ≥ n` lies in `B m u`, and `⟨0, _⟩ ∈ init 0`, then `w.val 0 + w.val (n - 1) ≤ 1`. -/
lemma lptRun_LPT_C1 {m d k : ℕ} (hk : 0 < k) (w : UnitWitness m d)
    (init : Fin k → Finset (Fin m)) (start : ℕ) (hstart : start ≤ m)
    (hinit_disj : ∀ i j, i ≠ j → Disjoint (init i) (init j))
    (hinit_cov : Finset.univ.biUnion init = Finset.univ.filter (fun g : Fin m => g.val < start))
    (h0_in : ∀ (hm : 0 < m), (⟨0, hm⟩ : Fin m) ∈ init ⟨0, hk⟩)
    (u : Fin k) (hu : bundleVal w.val (lptRun hk w.val init start m le_rfl u) < 1)
    (n : ℕ) (hn0 : 0 < n) (hnm : n ≤ m)
    (htail_in_u : ∀ j : Fin m, n ≤ j.val → j ∈ lptRun hk w.val init start m le_rfl u)
    (h0_pre : ⟨0, hk⟩ ≠ u → bundleVal w.val (init ⟨0, hk⟩) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m => n ≤ j.val), w.val j) ≤
        bundleVal w.val (lptRun hk w.val init start m le_rfl u)) :
    w.val ⟨0, by omega⟩ + w.val ⟨n - 1, by omega⟩ ≤ 1 := by
  have hm0 : 0 < m := by omega
  let g0 : Fin m := ⟨0, hm0⟩
  have hg0 : g0 ∈ Finset.univ.biUnion w.cell := by rw [w.cell_part.2]; exact Finset.mem_univ g0
  rcases Finset.mem_biUnion.mp hg0 with ⟨c, _, hg0c⟩
  by_cases hex : ∃ j ∈ w.cell c, j ≠ g0 ∧ j.val ≤ n - 1
  · rcases hex with ⟨j, hjc, hjne, hjle⟩
    have hsub : ({g0, j} : Finset (Fin m)) ⊆ w.cell c := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hg0c
      · rw [Finset.mem_singleton.mp hx]; exact hjc
    have hpair : w.val g0 + w.val j ≤ 1 := by
      calc w.val g0 + w.val j = ∑ x ∈ ({g0, j} : Finset (Fin m)), w.val x := by
            rw [Finset.sum_pair hjne.symm]
        _ ≤ ∑ x ∈ w.cell c, w.val x := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => w.nonneg x)
        _ = 1 := w.cell_val c
    have hmono : w.val ⟨n - 1, by omega⟩ ≤ w.val j := w.antitone hjle
    linarith
  · push_neg at hex
    -- Every `j ∈ w.cell c \ {g0}` has `n ≤ j.val`, so `1 - w.val g0 ≤ R`.
    let tail := Finset.univ.filter (fun j : Fin m => n ≤ j.val)
    have hsub_tail : (w.cell c).erase g0 ⊆ tail := by
      intro j hj
      have hjne := (Finset.mem_erase.mp hj).1
      have hjc := (Finset.mem_erase.mp hj).2
      have hgt := hex j hjc hjne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
    have h1_le : 1 - w.val g0 ≤ ∑ j ∈ tail, w.val j := by
      have her : ∑ j ∈ (w.cell c).erase g0, w.val j = 1 - w.val g0 := by
        rw [Finset.sum_erase_eq_sub hg0c, ← bundleVal, w.cell_val c]
      rw [← her]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_tail (fun x _ _ => w.nonneg x)
    by_cases h0u : (⟨0, hk⟩ : Fin k) = u
    · -- `g0 ∈ B m u` and `tail ⊆ B m u` and `g0 ∉ tail` (since `n > 0`), so `w.val g0 + R ≤ B m u < 1`!
      have hg0u : g0 ∈ lptRun hk w.val init start m le_rfl u := by
        rw [← h0u]; exact lptRun_mono hk w.val init start 0 m (Nat.zero_le m) le_rfl ⟨0, hk⟩ (h0_in hm0)
      have hsub_u : insert g0 tail ⊆ lptRun hk w.val init start m le_rfl u := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact hg0u
        · exact htail_in_u x (Finset.mem_filter.mp hxt).2
      have hg0_not_tail : g0 ∉ tail := by simp [tail, g0]; omega
      have hle_u : w.val g0 + ∑ j ∈ tail, w.val j ≤ bundleVal w.val (lptRun hk w.val init start m le_rfl u) := by
        rw [← Finset.sum_insert hg0_not_tail]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun x _ _ => w.nonneg x)
      linarith
    · -- `⟨0, hk⟩ ≠ u`: `w.val g0 ≤ bundleVal w.val (init 0)` and `bundleVal w.val (init 0) + R ≤ B m u < 1`!
      have hg0_le : w.val g0 ≤ bundleVal w.val (init ⟨0, hk⟩) :=
        Finset.single_le_sum (fun x _ => w.nonneg x) (h0_in hm0)
      have hpre := h0_pre h0u
      linarith

/-- For `(4, 5)` under R1 and R2, `lptRun` from `{{0}, {1}, {2}, {3}}` produces 4 single-balanced
    bundles covering `Fin m`, each of value `≥ 1`. -/
theorem lpt_four_of_five {m : ℕ} (w : UnitWitness m 5)
    (hR1 : ∀ g : Fin m, w.val g < 1)
    (hR2 : ∀ (hm : 5 < m), w.val ⟨4, by omega⟩ + w.val ⟨5, hm⟩ < 1) :
    ∃ B : Fin 4 → Finset (Fin m), IsPartition 4 B ∧
      (∀ r : Fin 4, (B r ∩ Finset.univ.filter (fun g : Fin m => g.val < 4)).card = 1) ∧
      (∀ r : Fin 4, 1 ≤ bundleVal w.val (B r)) := by
  have hm10 : 10 ≤ m := w.card_ge_two_mul_of_lt_one hR1
  have hR2' : w.val ⟨4, by omega⟩ + w.val ⟨5, by omega⟩ < 1 := hR2 (by omega)
  let init : Fin 4 → Finset (Fin m) := fun r => {⟨r.val, by omega⟩}
  have hinit_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (init i) (init j) := by
    intro i j hij
    simp only [init, Finset.disjoint_singleton]
    intro heq; exact hij (Fin.ext (congrArg (fun x : Fin m => x.val) heq))
  have hinit_cov : Finset.univ.biUnion init = Finset.univ.filter (fun g : Fin m => g.val < 4) := by
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, init, Finset.mem_singleton,
      Finset.mem_filter]
    constructor
    · rintro ⟨r, rfl⟩; exact r.isLt
    · intro hg; exact ⟨⟨g.val, hg⟩, rfl⟩
  let B := lptRun (by decide) w.val init 4 m le_rfl
  have hBpart : IsPartition 4 B := lptRun_isPartition (by decide) w.val init 4 (by omega) hinit_disj hinit_cov
  have hBsb : ∀ r : Fin 4, (B r ∩ Finset.univ.filter (fun g : Fin m => g.val < 4)).card = 1 := by
    intro r
    have heq : B r ∩ Finset.univ.filter (fun g : Fin m => g.val < 4) = {⟨r.val, by omega⟩} := by
      ext g
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hgB, hglt⟩
        have hg_in : g ∈ init ⟨g.val, hglt⟩ := by simp [init]
        have hg_Br' : g ∈ B ⟨g.val, hglt⟩ :=
          lptRun_mono (by decide) w.val init 4 0 m (Nat.zero_le m) le_rfl ⟨g.val, hglt⟩ hg_in
        have hr_eq : r = ⟨g.val, hglt⟩ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hBpart.1 r ⟨g.val, hglt⟩ hne) hgB hg_Br'
        exact Fin.ext (by simp [hr_eq])
      · rintro rfl
        exact ⟨lptRun_mono (by decide) w.val init 4 0 m (Nat.zero_le m) le_rfl r (by simp [lptRun, init]), r.isLt⟩
    rw [heq]; simp
  refine ⟨B, hBpart, hBsb, ?_⟩
  by_contra hnot
  push_neg at hnot
  obtain ⟨u, hu⟩ := hnot
  let F : Finset (Fin 4) := Finset.univ.filter (fun r => 1 ≤ bundleVal w.val (B r))
  have hu_notF : u ∉ F := by simp [F]; linarith
  have hFcard_le : F.card ≤ 3 := by
    have hlt : F.card < (Finset.univ : Finset (Fin 4)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hu_notF (h ▸ Finset.mem_univ u)⟩)
    simp at hlt; omega
  -- Extract triggers for all `r ∈ F`
  have htrig : ∀ r ∈ F, ∃ (t : ℕ) (ht : t < m), 4 ≤ t ∧
      lptChoice (by decide) w.val init 4 t ht = r ∧
      bundleVal w.val (lptRun (by decide) w.val init 4 t (Nat.le_of_lt ht) r) < 1 ∧
      1 ≤ bundleVal w.val (lptRun (by decide) w.val init 4 (t + 1) ht r) ∧
      B r = lptRun (by decide) w.val init 4 (t + 1) ht r := by
    intro r hr
    exact lptRun_exists_trigger (by decide) w.val w.nonneg init 4 (by omega) u hu r
      (by simpa [init, bundleVal] using hR1 ⟨r.val, by omega⟩) (Finset.mem_filter.mp hr).2
  -- Helper: value of `B r` at trigger `t` equals `pre(r) + w.val ⟨t, ht⟩`
  have hval_trig : ∀ (r : Fin 4) (t : ℕ) (ht : t < m), 4 ≤ t →
      lptChoice (by decide) w.val init 4 t ht = r →
      B r = lptRun (by decide) w.val init 4 (t + 1) ht r →
      bundleVal w.val (B r) = bundleVal w.val (lptRun (by decide) w.val init 4 t (Nat.le_of_lt ht) r) + w.val ⟨t, ht⟩ := by
    intro r t ht h4t hch hBeq
    rw [hBeq, lptRun_succ_ge (by decide) w.val init 4 t h4t ht, hch, Function.update_self]
    have hnot_mem : (⟨t, ht⟩ : Fin m) ∉ lptRun (by decide) w.val init 4 t (Nat.le_of_lt ht) r := by
      intro hmem
      have hcov := (lptRun_partition_prefix (by decide) w.val init 4 (by omega) hinit_disj hinit_cov t (Nat.le_of_lt ht) h4t).2
      have : (⟨t, ht⟩ : Fin m) ∈ Finset.univ.biUnion (lptRun (by decide) w.val init 4 t (Nat.le_of_lt ht)) :=
        Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hmem⟩
      rw [hcov] at this; simp at this
    unfold bundleVal; rw [Finset.sum_insert hnot_mem]; ring
  have htot5 : ∑ r : Fin 4, bundleVal w.val (B r) = 5 := by
    rw [sum_partition_eq_univ w.val hBpart]; simpa using w.total_val
  -- Split on `F.card ≤ 2` vs `F.card = 3`
  by_cases hF2 : F.card ≤ 2
  · -- `F.card ≤ 2`: `5 < 4 + ∑_{r ∈ F} w.val (t_r) ≤ 4 + (w.val 4 + w.val 5) < 5`!
    choose trig htrig_lt htrig_4 htrig_ch htrig_pre htrig_ge htrig_eq using htrig
    have hsum_F : ∑ r ∈ F, bundleVal w.val (B r) ≤ (F.card : ℝ) + ∑ r ∈ F.attach, w.val ⟨trig r.1 r.2, htrig_lt r.1 r.2⟩ := by
      have h1 : ∑ r ∈ F, bundleVal w.val (B r) = ∑ r ∈ F.attach, bundleVal w.val (B r.1) := (Finset.sum_attach F _).symm
      rw [h1]
      calc ∑ r ∈ F.attach, bundleVal w.val (B r.1)
          ≤ ∑ r ∈ F.attach, (1 + w.val ⟨trig r.1 r.2, htrig_lt r.1 r.2⟩) := by
            refine Finset.sum_le_sum (fun r _ => ?_)
            rw [hval_trig r.1 (trig r.1 r.2) (htrig_lt r.1 r.2) (htrig_4 r.1 r.2) (htrig_ch r.1 r.2) (htrig_eq r.1 r.2)]
            linarith [htrig_pre r.1 r.2]
        _ = (F.card : ℝ) + ∑ r ∈ F.attach, w.val ⟨trig r.1 r.2, htrig_lt r.1 r.2⟩ := by
            rw [Finset.sum_add_distrib]; simp
    have hsum_notF : ∑ r ∈ Finset.univ \ F, bundleVal w.val (B r) < ((Finset.univ \ F).card : ℝ) := by
      have hne : (Finset.univ \ F).Nonempty := ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notF⟩⟩
      calc ∑ r ∈ Finset.univ \ F, bundleVal w.val (B r)
          < ∑ _r ∈ Finset.univ \ F, (1 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hne (fun r hr => by
              have := (Finset.mem_sdiff.mp hr).2
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this; exact this)
        _ = ((Finset.univ \ F).card : ℝ) := by simp
    have htrig_sum_lt1 : ∑ r ∈ F.attach, w.val ⟨trig r.1 r.2, htrig_lt r.1 r.2⟩ < 1 := by
      rcases (by omega : F.card = 0 ∨ F.card = 1 ∨ F.card = 2) with h0 | h1 | h2
      · have hAe : F.attach = ∅ := Finset.card_eq_zero.mp (by rw [Finset.card_attach, h0])
        rw [hAe]; simp
      · obtain ⟨r0, hFe⟩ := Finset.card_eq_one.mp h1
        have hr0 : r0 ∈ F := by rw [hFe]; simp
        have hattach : F.attach = {⟨r0, hr0⟩} := by
          ext ⟨x, hx⟩; simp [hFe] at hx ⊢; exact hx
        rw [hattach, Finset.sum_singleton]; exact hR1 _
      · obtain ⟨r1, r2, hr12, hFe⟩ := Finset.card_eq_two.mp h2
        have hr1 : r1 ∈ F := by rw [hFe]; simp
        have hr2 : r2 ∈ F := by rw [hFe]; simp
        have hattach : F.attach = {⟨r1, hr1⟩, ⟨r2, hr2⟩} := by
          ext ⟨x, hx⟩
          simp only [Finset.mem_attach, true_iff, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq]
          simpa [hFe] using hx
        have hsubne : (⟨r1, hr1⟩ : ↥F) ≠ ⟨r2, hr2⟩ := fun h => hr12 (congrArg Subtype.val h)
        rw [hattach, Finset.sum_pair hsubne]
        have htne : trig r1 hr1 ≠ trig r2 hr2 := by
          intro heq
          have h1 := htrig_ch r1 hr1
          have h2 := htrig_ch r2 hr2
          have : lptChoice (by decide) w.val init 4 (trig r1 hr1) (htrig_lt r1 hr1) =
                 lptChoice (by decide) w.val init 4 (trig r2 hr2) (htrig_lt r2 hr2) := by
            congr 1
          exact hr12 (h1.symm.trans (this.trans h2))
        rcases lt_or_gt_of_ne htne with hlt | hgt
        · have h1 : w.val ⟨trig r1 hr1, htrig_lt r1 hr1⟩ ≤ w.val ⟨4, by omega⟩ := w.antitone (htrig_4 r1 hr1)
          have h2 : w.val ⟨trig r2 hr2, htrig_lt r2 hr2⟩ ≤ w.val ⟨5, by omega⟩ := w.antitone (by change 5 ≤ trig r2 hr2; have := htrig_4 r1 hr1; omega)
          linarith
        · have h1 : w.val ⟨trig r2 hr2, htrig_lt r2 hr2⟩ ≤ w.val ⟨4, by omega⟩ := w.antitone (htrig_4 r2 hr2)
          have h2 : w.val ⟨trig r1 hr1, htrig_lt r1 hr1⟩ ≤ w.val ⟨5, by omega⟩ := w.antitone (by change 5 ≤ trig r1 hr1; have := htrig_4 r2 hr2; omega)
          linarith
    have hsplit : ∑ r : Fin 4, bundleVal w.val (B r) =
        ∑ r ∈ F, bundleVal w.val (B r) + ∑ r ∈ Finset.univ \ F, bundleVal w.val (B r) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hcard_sum : (F.card : ℝ) + ((Finset.univ \ F).card : ℝ) = 4 := by
      have : F.card + (Finset.univ \ F).card = 4 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]; simp; omega
      exact_mod_cast this
    linarith
  · -- `F.card = 3`, so `u` is the unique unfinished bundle!
    have hF3 : F.card = 3 := by omega
    have hF_eq : F = Finset.univ.erase u := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr; exact Finset.mem_erase.mpr ⟨fun h => hu_notF (h ▸ hr), Finset.mem_univ r⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ u)]; simp [hF3]
    choose trig htrig_lt htrig_4 htrig_ch htrig_pre htrig_ge htrig_eq using htrig
    -- Extract the 3 triggers `t1 < t2 < t3` by sorting `F.attach.image (fun r => trig r.1 r.2)`
    let Tset : Finset ℕ := F.attach.image (fun r => trig r.1 r.2)
    have htrig_inj : Set.InjOn (fun r : ↥F => trig r.1 r.2) (F.attach : Set ↥F) := by
      intro a _ b _ hab
      have h1 := htrig_ch a.1 a.2
      have h2 := htrig_ch b.1 b.2
      have h3 : lptChoice (by decide) w.val init 4 (trig a.1 a.2) (htrig_lt a.1 a.2) =
                lptChoice (by decide) w.val init 4 (trig b.1 b.2) (htrig_lt b.1 b.2) := by congr 1
      exact Subtype.ext (h1.symm.trans (h3.trans h2))
    have hTcard : Tset.card = 3 := by
      rw [Finset.card_image_of_injOn htrig_inj, Finset.card_attach, hF3]
    let L := Tset.sort (· ≤ ·)
    have hLlen : L.length = 3 := by rw [Finset.length_sort]; exact hTcard
    have hLnd : L.Nodup := Finset.sort_nodup _ _
    have hLsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    rcases List.length_eq_three.mp hLlen with ⟨t1, t2, t3, hLeq⟩
    rw [hLeq] at hLnd hLsorted
    have ht1T : t1 ∈ Tset := (Finset.mem_sort (· ≤ ·)).mp (by change t1 ∈ L; rw [hLeq]; simp)
    have ht2T : t2 ∈ Tset := (Finset.mem_sort (· ≤ ·)).mp (by change t2 ∈ L; rw [hLeq]; simp)
    have ht3T : t3 ∈ Tset := (Finset.mem_sort (· ≤ ·)).mp (by change t3 ∈ L; rw [hLeq]; simp)
    have ht12_lt : t1 < t2 := lt_of_le_of_ne (by simp [List.pairwise_cons] at hLsorted; exact hLsorted.1.1)
      (by simp [List.nodup_cons] at hLnd; exact hLnd.1.1)
    have ht23_lt : t2 < t3 := lt_of_le_of_ne (by simp [List.pairwise_cons] at hLsorted; exact hLsorted.2)
      (by simp [List.nodup_cons] at hLnd; exact hLnd.2)
    rcases Finset.mem_image.mp ht1T with ⟨⟨r1, hr1⟩, _, htr1⟩
    rcases Finset.mem_image.mp ht2T with ⟨⟨r2, hr2⟩, _, htr2⟩
    rcases Finset.mem_image.mp ht3T with ⟨⟨r3, hr3⟩, _, htr3⟩
    have ht1_lt : t1 < m := htr1 ▸ htrig_lt r1 hr1
    have ht2_lt : t2 < m := htr2 ▸ htrig_lt r2 hr2
    have ht3_lt : t3 < m := htr3 ▸ htrig_lt r3 hr3
    have ht1_4 : 4 ≤ t1 := htr1 ▸ htrig_4 r1 hr1
    have hr12 : r1 ≠ r2 := fun h => by subst h; omega
    have hr13 : r1 ≠ r3 := fun h => by subst h; omega
    have hr23 : r2 ≠ r3 := fun h => by subst h; omega
    have hF_triple : F = {r1, r2, r3} := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr
        have htr : trig r hr ∈ Tset := Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩
        have hmemL : trig r hr ∈ L := (Finset.mem_sort (· ≤ ·)).mpr htr
        rw [hLeq] at hmemL
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemL
        rcases hmemL with h | h | h
        · have : (⟨r, hr⟩ : ↥F) = ⟨r1, hr1⟩ := htrig_inj (Finset.mem_attach _ _) (Finset.mem_attach _ _) (h.trans htr1.symm)
          have h' : r = r1 := congrArg Subtype.val this
          simp [h']
        · have : (⟨r, hr⟩ : ↥F) = ⟨r2, hr2⟩ := htrig_inj (Finset.mem_attach _ _) (Finset.mem_attach _ _) (h.trans htr2.symm)
          have h' : r = r2 := congrArg Subtype.val this
          simp [h']
        · have : (⟨r, hr⟩ : ↥F) = ⟨r3, hr3⟩ := htrig_inj (Finset.mem_attach _ _) (Finset.mem_attach _ _) (h.trans htr3.symm)
          have h' : r = r3 := congrArg Subtype.val this
          simp [h']
      · rw [Finset.card_insert_of_notMem (by simp [hr12, hr13]), Finset.card_pair hr23, hF3]
    have hsum4 : bundleVal w.val (B r1) + bundleVal w.val (B r2) + bundleVal w.val (B r3) + bundleVal w.val (B u) = 5 := by
      have h1 : ∑ r : Fin 4, bundleVal w.val (B r) = bundleVal w.val (B u) + ∑ r ∈ F, bundleVal w.val (B r) := by
        rw [hF_eq, (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm]
      rw [hF_triple, Finset.sum_insert (by simp [hr12, hr13]), Finset.sum_pair hr23] at h1
      linarith
    have hB1_eq : bundleVal w.val (B r1) = bundleVal w.val (lptRun (by decide) w.val init 4 t1 (Nat.le_of_lt ht1_lt) r1) + w.val ⟨t1, ht1_lt⟩ := by
      subst htr1; exact hval_trig r1 _ (htrig_lt r1 hr1) (htrig_4 r1 hr1) (htrig_ch r1 hr1) (htrig_eq r1 hr1)
    have hB2_eq : bundleVal w.val (B r2) = bundleVal w.val (lptRun (by decide) w.val init 4 t2 (Nat.le_of_lt ht2_lt) r2) + w.val ⟨t2, ht2_lt⟩ := by
      subst htr2; exact hval_trig r2 _ (htrig_lt r2 hr2) (htrig_4 r2 hr2) (htrig_ch r2 hr2) (htrig_eq r2 hr2)
    have hB3_eq : bundleVal w.val (B r3) = bundleVal w.val (lptRun (by decide) w.val init 4 t3 (Nat.le_of_lt ht3_lt) r3) + w.val ⟨t3, ht3_lt⟩ := by
      subst htr3; exact hval_trig r3 _ (htrig_lt r3 hr3) (htrig_4 r3 hr3) (htrig_ch r3 hr3) (htrig_eq r3 hr3)
    -- Step A: Contiguous Triggers (`t1 + 1 = t2` and `t2 + 1 = t3`)!
    have hcontig : t1 + 1 = t2 ∧ t2 + 1 = t3 := by
      by_contra hnot_c
      have hex_gap : ∃ j : ℕ, t1 < j ∧ j < t3 ∧ j ≠ t2 := by
        by_cases h1 : t1 + 1 < t2
        · exact ⟨t1 + 1, by omega, by omega, by omega⟩
        · exact ⟨t2 + 1, by omega, by omega, by omega⟩
      obtain ⟨j, hj1, hj3, hj2⟩ := hex_gap
      have hj_lt : j < m := by omega
      let a := lptChoice (by decide) w.val init 4 j hj_lt
      have ha_lt1_at_j : bundleVal w.val (lptRun (by decide) w.val init 4 j (Nat.le_of_lt hj_lt) a) < 1 :=
        (lptChoice_spec (by decide) w.val w.nonneg init 4 j hj_lt u hu).1
      -- `a` cannot trigger at `j` (since `j ∉ {t1, t2, t3}`), so `B_{j+1} a` is STILL `< 1`!
      have ha_after_lt1 : bundleVal w.val (lptRun (by decide) w.val init 4 (j + 1) hj_lt a) < 1 := by
        by_contra hge; push_neg at hge
        have haF : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ a,
          hge.trans (lptRun_val_mono (by decide) w.val w.nonneg init 4 (j + 1) m hj_lt le_rfl a)⟩
        have hta_eq : trig a haF = j := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · -- `trig a < j`, so `B_j a = B m a ≥ 1`, contradicting `ha_lt1_at_j`!
            have hge1 : 1 ≤ bundleVal w.val (lptRun (by decide) w.val init 4 j (Nat.le_of_lt hj_lt) a) :=
              (htrig_ge a haF).trans (lptRun_val_mono (by decide) w.val w.nonneg init 4 (trig a haF + 1) j hlt (Nat.le_of_lt hj_lt) a)
            linarith
          · -- `j < trig a`, so `j + 1 ≤ trig a`, hence `1 ≤ B_{j+1} a ≤ B_{trig a} a < 1`, contradiction!
            have hle1 : 1 ≤ bundleVal w.val (lptRun (by decide) w.val init 4 (trig a haF) (Nat.le_of_lt (htrig_lt a haF)) a) :=
              hge.trans (lptRun_val_mono (by decide) w.val w.nonneg init 4 (j + 1) (trig a haF) hgt (Nat.le_of_lt (htrig_lt a haF)) a)
            linarith [htrig_pre a haF]
        rw [hF_triple] at haF
        simp only [Finset.mem_insert, Finset.mem_singleton] at haF
        rcases haF with rfl | rfl | rfl
        · dsimp only at htr1; omega
        · dsimp only at htr2; omega
        · dsimp only at htr3; omega
      -- `B_{j+1} a = insert j (B_j a)` so `B_j a + w.val j < 1`
      have hj_not_in : (⟨j, hj_lt⟩ : Fin m) ∉ lptRun (by decide) w.val init 4 j (Nat.le_of_lt hj_lt) a := by
        intro hmem
        have hcov := (lptRun_partition_prefix (by decide) w.val init 4 (by omega) hinit_disj hinit_cov j (Nat.le_of_lt hj_lt) (by omega)).2
        have : (⟨j, hj_lt⟩ : Fin m) ∈ Finset.univ.biUnion (lptRun (by decide) w.val init 4 j (Nat.le_of_lt hj_lt)) :=
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hmem⟩
        rw [hcov] at this; simp at this
      have ha_step_val : bundleVal w.val (lptRun (by decide) w.val init 4 j (Nat.le_of_lt hj_lt) a) + w.val ⟨j, hj_lt⟩ < 1 := by
        rw [lptRun_succ_ge (by decide) w.val init 4 j (by omega) hj_lt, Function.update_self] at ha_after_lt1
        unfold bundleVal at ha_after_lt1 ⊢; rw [Finset.sum_insert hj_not_in] at ha_after_lt1
        linarith
      -- At step `t1`, `r1` was chosen as minimum active bundle, and `a` was active at `t1`!
      have ha_at_t1 : bundleVal w.val (lptRun (by decide) w.val init 4 t1 (Nat.le_of_lt ht1_lt) a) < 1 :=
        lt_of_le_of_lt (lptRun_val_mono (by decide) w.val w.nonneg init 4 t1 j (Nat.le_of_lt hj1) (Nat.le_of_lt hj_lt) a) ha_lt1_at_j
      have hr1_le_a : bundleVal w.val (lptRun (by decide) w.val init 4 t1 (Nat.le_of_lt ht1_lt) r1) ≤
          bundleVal w.val (lptRun (by decide) w.val init 4 t1 (Nat.le_of_lt ht1_lt) a) := by
        have hspec := (lptChoice_spec (by decide) w.val w.nonneg init 4 t1 ht1_lt u hu).2 a ha_at_t1
        have hch1 : lptChoice (by decide) w.val init 4 t1 ht1_lt = r1 := by subst htr1; exact htrig_ch r1 hr1
        simpa [hch1] using hspec
      have ha_mono : bundleVal w.val (lptRun (by decide) w.val init 4 t1 (Nat.le_of_lt ht1_lt) a) ≤
          bundleVal w.val (lptRun (by decide) w.val init 4 j (Nat.le_of_lt hj_lt) a) :=
        lptRun_val_mono (by decide) w.val w.nonneg init 4 t1 j (Nat.le_of_lt hj1) (Nat.le_of_lt hj_lt) a
      have hpre2 : bundleVal w.val (lptRun (by decide) w.val init 4 t2 (Nat.le_of_lt ht2_lt) r2) < 1 := by
        subst htr2; exact htrig_pre r2 hr2
      have hpre3 : bundleVal w.val (lptRun (by decide) w.val init 4 t3 (Nat.le_of_lt ht3_lt) r3) < 1 := by
        subst htr3; exact htrig_pre r3 hr3
      have hmono_j3 : w.val ⟨t3, ht3_lt⟩ ≤ w.val ⟨j, hj_lt⟩ := w.antitone (Nat.le_of_lt hj3)
      have hmono_t1 : w.val ⟨t1, ht1_lt⟩ ≤ w.val ⟨4, by omega⟩ := w.antitone ht1_4
      have hmono_t2 : w.val ⟨t2, ht2_lt⟩ ≤ w.val ⟨5, by omega⟩ := w.antitone (by change 5 ≤ t2; omega)
      linarith
    -- Step B: Tail `R` goes into `B u`, so `B_t r < 1 - R` for all `r` and `t ≤ t1`!
    let n := t3 + 1
    have hnm : n ≤ m := ht3_lt
    let tail := Finset.univ.filter (fun j : Fin m => n ≤ j.val)
    let R := ∑ j ∈ tail, w.val j
    have hR_nonneg : 0 ≤ R := Finset.sum_nonneg (fun j _ => w.nonneg j)
    have htail_in_u : ∀ j : Fin m, n ≤ j.val → j ∈ B u := by
      intro j hj
      have hj_ge4 : 4 ≤ j.val := by omega
      have hch_u : lptChoice (by decide) w.val init 4 j.val j.isLt = u := by
        by_contra hne
        have hcF : lptChoice (by decide) w.val init 4 j.val j.isLt ∈ F := by
          rw [hF_eq]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        have hlt1 := (lptChoice_spec (by decide) w.val w.nonneg init 4 j.val j.isLt u hu).1
        -- `trig c ≤ t3 < j.val`, so `1 ≤ B_{j.val} c`, contradiction!
        have htc_le : trig _ hcF ≤ t3 := by
          have hmemL : trig _ hcF ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨⟨_, hcF⟩, Finset.mem_attach _ _, rfl⟩)
          rw [hLeq] at hmemL; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemL
          rcases hmemL with h | h | h <;> omega
        have hge1 : 1 ≤ bundleVal w.val (lptRun (by decide) w.val init 4 j.val (Nat.le_of_lt j.isLt) _) :=
          (htrig_ge _ hcF).trans (lptRun_val_mono (by decide) w.val w.nonneg init 4 (trig _ hcF + 1) j.val (by omega) (Nat.le_of_lt j.isLt) _)
        linarith
      have hj_in_succ : j ∈ lptRun (by decide) w.val init 4 (j.val + 1) j.isLt u := by
        rw [lptRun_succ_ge (by decide) w.val init 4 j.val hj_ge4 j.isLt, hch_u, Function.update_self]
        exact Finset.mem_insert_self _ _
      exact lptRun_mono (by decide) w.val init 4 (j.val + 1) m j.isLt le_rfl u hj_in_succ
    have hBu_le : ∀ (t : ℕ) (ht : t ≤ n),
        bundleVal w.val (lptRun (by decide) w.val init 4 t (ht.trans hnm) u) + R ≤ bundleVal w.val (B u) := by
      intro t ht
      have hdisj : Disjoint (lptRun (by decide) w.val init 4 t (ht.trans hnm) u) tail := by
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        have hcov := (lptRun_partition_prefix (by decide) w.val init 4 (by omega) hinit_disj hinit_cov (max 4 t) (by omega) (le_max_left _ _)).2
        have hg' : g ∈ lptRun (by decide) w.val init 4 (max 4 t) (by omega) u :=
          lptRun_mono (by decide) w.val init 4 t (max 4 t) (le_max_right _ _) (by omega) u hg1
        have : g ∈ Finset.univ.biUnion (lptRun (by decide) w.val init 4 (max 4 t) (by omega)) :=
          Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hg'⟩
        rw [hcov] at this; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        have hgn := (Finset.mem_filter.mp hg2).2
        omega
      have hsub : lptRun (by decide) w.val init 4 t (ht.trans hnm) u ∪ tail ⊆ B u :=
        Finset.union_subset (lptRun_mono (by decide) w.val init 4 t m (ht.trans hnm) le_rfl u)
          (fun g hg => htail_in_u g (Finset.mem_filter.mp hg).2)
      calc bundleVal w.val (lptRun (by decide) w.val init 4 t (ht.trans hnm) u) + R
          = bundleVal w.val (lptRun (by decide) w.val init 4 t (ht.trans hnm) u ∪ tail) := by
            unfold bundleVal R; rw [Finset.sum_union hdisj]
        _ ≤ bundleVal w.val (B u) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => w.nonneg g)
    have hpre_le_u : ∀ (r : Fin 4) (hr : r ∈ F),
        bundleVal w.val (lptRun (by decide) w.val init 4 (trig r hr) (Nat.le_of_lt (htrig_lt r hr)) r) + R < 1 := by
      intro r hr
      have hu_act : bundleVal w.val (lptRun (by decide) w.val init 4 (trig r hr) (Nat.le_of_lt (htrig_lt r hr)) u) < 1 :=
        lt_of_le_of_lt (lptRun_val_mono (by decide) w.val w.nonneg init 4 (trig r hr) m (Nat.le_of_lt (htrig_lt r hr)) le_rfl u) hu
      have hspec := (lptChoice_spec (by decide) w.val w.nonneg init 4 (trig r hr) (htrig_lt r hr) u hu).2 u hu_act
      rw [htrig_ch r hr] at hspec
      have htr_le : trig r hr ≤ n := by
        have hmemL : trig r hr ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩)
        rw [hLeq] at hmemL; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemL
        rcases hmemL with h | h | h <;> omega
      linarith [hBu_le (trig r hr) htr_le]
    -- Step C: `n ≤ 10` (else `t1 ≥ 8, t2 ≥ 9, t3 ≥ 10`, contradicting `pigeonhole_three`)
    have hn_le10 : n ≤ 10 := by
      by_contra hgt10; push_neg at hgt10
      have hp3 := w.pigeonhole_three (by omega) (by omega)
      have h1 : w.val ⟨t1, ht1_lt⟩ ≤ w.val ⟨8, by omega⟩ := w.antitone (by change 8 ≤ t1; omega)
      have h2 : w.val ⟨t2, ht2_lt⟩ ≤ w.val ⟨9, by omega⟩ := w.antitone (by change 9 ≤ t2; omega)
      have h3 : w.val ⟨t3, ht3_lt⟩ ≤ w.val ⟨10, by omega⟩ := w.antitone (by change 10 ≤ t3; omega)
      have hp1 : bundleVal w.val (lptRun (by decide) w.val init 4 t1 (Nat.le_of_lt ht1_lt) r1) + R < 1 := by
        subst htr1; exact hpre_le_u r1 hr1
      have hp2 : bundleVal w.val (lptRun (by decide) w.val init 4 t2 (Nat.le_of_lt ht2_lt) r2) + R < 1 := by
        subst htr2; exact hpre_le_u r2 hr2
      have hp3' : bundleVal w.val (lptRun (by decide) w.val init 4 t3 (Nat.le_of_lt ht3_lt) r3) + R < 1 := by
        subst htr3; exact hpre_le_u r3 hr3
      linarith
    -- Step D: LPT-C1 (`w.val 0 + w.val t3 ≤ 1`)
    have hLPT_C1 : w.val ⟨0, by omega⟩ + w.val ⟨t3, ht3_lt⟩ ≤ 1 := by
      have h := lptRun_LPT_C1 (by decide) w init 4 (by omega) hinit_disj hinit_cov
        (fun hm => by simp [init]) u hu n (by omega) hnm htail_in_u (fun h0u => by
          have h0F : (0 : Fin 4) ∈ F := by rw [hF_eq]; exact Finset.mem_erase.mpr ⟨h0u, Finset.mem_univ _⟩
          have hmono0 : bundleVal w.val (init 0) ≤
              bundleVal w.val (lptRun (by decide) w.val init 4 (trig 0 h0F) (Nat.le_of_lt (htrig_lt 0 h0F)) 0) :=
            lptRun_val_mono (by decide) w.val w.nonneg init 4 0 (trig 0 h0F) (Nat.zero_le _) (Nat.le_of_lt (htrig_lt 0 h0F)) 0
          have hu_act : bundleVal w.val (lptRun (by decide) w.val init 4 (trig 0 h0F) (Nat.le_of_lt (htrig_lt 0 h0F)) u) < 1 :=
            lt_of_le_of_lt (lptRun_val_mono (by decide) w.val w.nonneg init 4 (trig 0 h0F) m (Nat.le_of_lt (htrig_lt 0 h0F)) le_rfl u) hu
          have hspec := (lptChoice_spec (by decide) w.val w.nonneg init 4 (trig 0 h0F) (htrig_lt 0 h0F) u hu).2 u hu_act
          rw [htrig_ch 0 h0F] at hspec
          have htr_le : trig 0 h0F ≤ n := by
            have hmemL : trig 0 h0F ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨⟨0, h0F⟩, Finset.mem_attach _ _, rfl⟩)
            rw [hLeq] at hmemL; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemL
            rcases hmemL with h | h | h <;> omega
          have hbu := hBu_le (trig 0 h0F) htr_le
          change bundleVal w.val (init 0) + R ≤ bundleVal w.val (B u)
          linarith)
      simpa [n] using h
    -- Step E: At step `t1 = n - 3`, every `r : Fin 4` has `B_{t1} r < 1 - R`, and
    -- `∑ r : Fin 4, B_{t1} r + (t1 + t2 + t3) + R = 5`!
    let Bt1 := lptRun (by decide) w.val init 4 t1 (Nat.le_of_lt ht1_lt)
    have hBt1_lt : ∀ r : Fin 4, bundleVal w.val (Bt1 r) + R < 1 := by
      intro r
      by_cases hru : r = u
      · subst hru; linarith [hBu_le t1 (by omega)]
      · have hrF : r ∈ F := by rw [hF_eq]; exact Finset.mem_erase.mpr ⟨hru, Finset.mem_univ r⟩
        have ht1_le_tr : t1 ≤ trig r hrF := by
          have hmemL : trig r hrF ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨⟨r, hrF⟩, Finset.mem_attach _ _, rfl⟩)
          rw [hLeq] at hmemL; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemL
          rcases hmemL with h | h | h <;> omega
        have hmono := lptRun_val_mono (by decide) w.val w.nonneg init 4 t1 (trig r hrF) ht1_le_tr (Nat.le_of_lt (htrig_lt r hrF)) r
        linarith [hpre_le_u r hrF]
    have hBt1_sum : ∑ r : Fin 4, bundleVal w.val (Bt1 r) + w.val ⟨t1, ht1_lt⟩ + w.val ⟨t2, ht2_lt⟩ + w.val ⟨t3, ht3_lt⟩ + R = 5 := by
      obtain ⟨hdisj_t1, hcov_t1⟩ := lptRun_partition_prefix (by decide) w.val init 4 (by omega) hinit_disj hinit_cov t1 (Nat.le_of_lt ht1_lt) ht1_4
      have h1 : ∑ r : Fin 4, bundleVal w.val (Bt1 r) = ∑ g ∈ Finset.univ.filter (fun g : Fin m => g.val < t1), w.val g := by
        unfold bundleVal
        rw [← Finset.sum_biUnion (fun a _ b _ hab => hdisj_t1 a b hab), hcov_t1]
      rw [h1]
      have hsplit_univ : (Finset.univ : Finset (Fin m)) =
          Finset.univ.filter (fun g : Fin m => g.val < t1) ∪
          ({⟨t1, ht1_lt⟩, ⟨t2, ht2_lt⟩, ⟨t3, ht3_lt⟩} : Finset (Fin m)) ∪ tail := by
        ext g
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, Finset.mem_insert,
          Finset.mem_singleton, tail, true_iff]
        by_cases h1' : g.val < t1
        · exact Or.inl (Or.inl h1')
        · by_cases h2' : n ≤ g.val
          · exact Or.inr h2'
          · refine Or.inl (Or.inr ?_)
            rcases (by omega : g.val = t1 ∨ g.val = t2 ∨ g.val = t3) with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Fin.ext h))
      have hd1 : Disjoint (Finset.univ.filter (fun g : Fin m => g.val < t1)) ({⟨t1, ht1_lt⟩, ⟨t2, ht2_lt⟩, ⟨t3, ht3_lt⟩} : Finset (Fin m)) := by
        rw [Finset.disjoint_left]; intro g hg1 hg2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hg1 hg2
        rcases hg2 with rfl | rfl | rfl <;> (dsimp at *; omega)
      have hd2 : Disjoint (Finset.univ.filter (fun g : Fin m => g.val < t1) ∪ {⟨t1, ht1_lt⟩, ⟨t2, ht2_lt⟩, ⟨t3, ht3_lt⟩}) tail := by
        rw [Finset.disjoint_left]; intro g hg1 hg2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, tail] at hg1 hg2
        rcases hg1 with h | rfl | rfl | rfl <;> (dsimp at *; omega)
      have htot := w.total_val
      rw [hsplit_univ, Finset.sum_union hd2, Finset.sum_union hd1] at htot
      have htriple : ∑ g ∈ ({⟨t1, ht1_lt⟩, ⟨t2, ht2_lt⟩, ⟨t3, ht3_lt⟩} : Finset (Fin m)), w.val g =
          w.val ⟨t1, ht1_lt⟩ + w.val ⟨t2, ht2_lt⟩ + w.val ⟨t3, ht3_lt⟩ := by
        rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega),
            Finset.sum_pair (by simp [Fin.ext_iff]; omega)]; ring
      rw [htriple] at htot
      norm_num at htot
      linarith
    -- Key contradiction lemma: if `∃ r : Fin 4` with `bundleVal w.val (Bt1 r) = w.val 0`, DONE!
    have hkill : ∀ r : Fin 4, bundleVal w.val (Bt1 r) = w.val ⟨0, by omega⟩ → False := by
      intro r hr0
      have hsum_er : ∑ i : Fin 4, bundleVal w.val (Bt1 i) =
          bundleVal w.val (Bt1 r) + ∑ i ∈ Finset.univ.erase r, bundleVal w.val (Bt1 i) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
      have h3lt : ∑ i ∈ Finset.univ.erase r, bundleVal w.val (Bt1 i) < 3 * (1 - R) := by
        have hcard3 : (Finset.univ.erase r : Finset (Fin 4)).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r)]; simp
        have hne3 : (Finset.univ.erase r : Finset (Fin 4)).Nonempty := Finset.card_pos.mp (by omega)
        calc ∑ i ∈ Finset.univ.erase r, bundleVal w.val (Bt1 i)
            < ∑ _i ∈ Finset.univ.erase r, (1 - R) :=
              Finset.sum_lt_sum_of_nonempty hne3 (fun i _ => by linarith [hBt1_lt i])
          _ = 3 * (1 - R) := by rw [Finset.sum_const, hcard3]; norm_num
      have h12 : w.val ⟨t1, ht1_lt⟩ + w.val ⟨t2, ht2_lt⟩ < 1 := by
        have h1 : w.val ⟨t1, ht1_lt⟩ ≤ w.val ⟨4, by omega⟩ := w.antitone ht1_4
        have h2 : w.val ⟨t2, ht2_lt⟩ ≤ w.val ⟨5, by omega⟩ := w.antitone (by change 5 ≤ t2; omega)
        linarith
      linarith
    -- Now find such an `r`: either `Bt1 0 = init 0`, or `Bt1 0` got an item in `[4, t1)`, leaving
    -- some `r ∈ {1, 2, 3}` with `Bt1 r = init r` and `w.val r = w.val 0`!
    by_cases h0_eq : Bt1 0 = init 0
    · exact hkill 0 (by simp [h0_eq, init, bundleVal])
    · -- `Bt1 0` strictly contains `init 0`, so `(Bt1 0).card ≥ 2`.
      have hsub0 : init 0 ⊆ Bt1 0 := lptRun_mono (by decide) w.val init 4 0 t1 (Nat.zero_le t1) (Nat.le_of_lt ht1_lt) 0
      have hcard0 : 2 ≤ (Bt1 0).card := by
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub0, Ne.symm h0_eq⟩)
        simp [init] at hlt; omega
      -- Total cardinality of `Bt1 r` over all `r : Fin 4` is `t1 ≤ 7`.
      obtain ⟨hdisj_t1, hcov_t1⟩ := lptRun_partition_prefix (by decide) w.val init 4 (by omega) hinit_disj hinit_cov t1 (Nat.le_of_lt ht1_lt) ht1_4
      have htot_card : ∑ r : Fin 4, (Bt1 r).card = t1 := by
        rw [← Finset.card_biUnion (fun a _ b _ hab => hdisj_t1 a b hab), hcov_t1]
        have hbij : Finset.univ.filter (fun g : Fin m => g.val < t1) =
            (Finset.range t1).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨fun h => ⟨g.val, Finset.mem_range.mpr h, Fin.ext rfl⟩,
                 fun ⟨k, hk, h⟩ => h ▸ Finset.mem_range.mp hk⟩
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      -- Since `t1 = n - 3 ≤ 7` and `(Bt1 0).card ≥ 2`, there exists `r ≠ 0` with `(Bt1 r).card = 1`!
      have hex_r : ∃ r : Fin 4, r ≠ 0 ∧ (Bt1 r).card = 1 := by
        by_contra hall; push_neg at hall
        have hge2 : ∀ r : Fin 4, 2 ≤ (Bt1 r).card := by
          intro r
          by_cases hr0 : r = 0
          · exact hr0 ▸ hcard0
          · have hsubr : init r ⊆ Bt1 r := lptRun_mono (by decide) w.val init 4 0 t1 (Nat.zero_le t1) (Nat.le_of_lt ht1_lt) r
            have hge1 : 1 ≤ (Bt1 r).card := by
              have := Finset.card_le_card hsubr; simp only [lptRun, init, Finset.card_singleton] at this; exact this
            have hne1 := hall r hr0
            omega
        have hsum8 : 8 ≤ ∑ r : Fin 4, (Bt1 r).card := by
          calc 8 = ∑ _r : Fin 4, 2 := by decide
            _ ≤ ∑ r : Fin 4, (Bt1 r).card := Finset.sum_le_sum (fun r _ => hge2 r)
        omega
      obtain ⟨r, hr0, hcard_r⟩ := hex_r
      have hBt1_r : Bt1 r = init r :=
        (Finset.eq_of_subset_of_card_le (lptRun_mono (by decide) w.val init 4 0 t1 (Nat.zero_le t1) (Nat.le_of_lt ht1_lt) r)
          (by change (Bt1 r).card ≤ (init r).card; simp [init, hcard_r])).symm
      -- Find an item `j` with `4 ≤ j < t1` placed into `Bt1 0`!
      have hex_j : ∃ (j : ℕ) (hj4 : 4 ≤ j) (hjt1 : j < t1), lptChoice (by decide) w.val init 4 j (by omega) = 0 := by
        by_contra hnone; push_neg at hnone
        -- If `lptChoice ≠ 0` for all `4 ≤ j < t1`, then `Bt1 0 = init 0`, contradiction!
        have hconst0 : ∀ s (hs : s ≤ t1), lptRun (by decide) w.val init 4 s (by omega) 0 = init 0 := by
          intro s
          induction s with
          | zero => intro _; rfl
          | succ s ih =>
            intro hs
            by_cases h4s : 4 ≤ s
            · rw [lptRun_succ_ge (by decide) w.val init 4 s h4s (by omega)]
              rw [Function.update_of_ne (Ne.symm (hnone s h4s (by omega)))]
              exact ih (by omega)
            · simp only [lptRun, h4s, ↓reduceIte]; exact ih (by omega)
        exact h0_eq (hconst0 t1 le_rfl)
      obtain ⟨j, hj4, hjt1, hchj⟩ := hex_j
      have hBr_j : lptRun (by decide) w.val init 4 j (by omega) r = init r := by
        apply Finset.Subset.antisymm
        · rw [← hBt1_r]; exact lptRun_mono (by decide) w.val init 4 j t1 (Nat.le_of_lt hjt1) (Nat.le_of_lt ht1_lt) r
        · exact lptRun_mono (by decide) w.val init 4 0 j (Nat.zero_le j) (by omega) r
      have hspec := (lptChoice_spec (by decide) w.val w.nonneg init 4 j (by omega) u hu).2 r
        (by rw [hBr_j]; simpa [init, bundleVal] using hR1 ⟨r.val, by omega⟩)
      rw [hchj, hBr_j] at hspec
      have h0_le_j : w.val ⟨0, by omega⟩ ≤ bundleVal w.val (lptRun (by decide) w.val init 4 j (by omega) 0) := by
        have := lptRun_val_mono (by decide) w.val w.nonneg init 4 0 j (Nat.zero_le j) (by omega) 0
        simpa [lptRun, init, bundleVal] using this
      have hr_le_0 : w.val ⟨r.val, by omega⟩ ≤ w.val ⟨0, by omega⟩ := w.antitone (Nat.zero_le r.val)
      have hval_eq : w.val ⟨r.val, by omega⟩ = w.val ⟨0, by omega⟩ := by
        simp only [init, bundleVal, Finset.sum_singleton] at hspec h0_le_j; linarith
      exact hkill r (by rw [hBt1_r]; simpa [init, bundleVal] using hval_eq)

/-- `1`-out-of-`5` MMS for 4 agents. -/
theorem mms_4_of_5 {M : Type*} [Fintype M] [DecidableEq M]
    (v : Fin 4 → M → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A : Fin 4 → Finset M, IsPartition 4 A ∧
      ∀ i : Fin 4, mms (v i) 5 (by decide) ≤ bundleVal (v i) (A i) := by
  refine reduce_to_ordered_unit_witness (by decide) (by decide) (fun m w => ?_) v hv
  have hm0 : 0 < m := by
    by_contra h0; push_neg at h0
    have hm : m = 0 := by omega
    subst hm; have := (w 0).total_val; simp at this
  by_cases hR1 : ∃ i : Fin 4, 1 ≤ (w i).val ⟨0, hm0⟩
  · obtain ⟨i0, hi0⟩ := hR1
    refine reduce_one_agent (by decide) mms_3_of_4 w i0 {⟨0, hm0⟩} (by simpa [bundleVal] using hi0) ?_
    intro j _
    have h := (w j).mms_sdiff_singleton_ge_one (by decide) ⟨0, hm0⟩
    exact h.trans (mms_le_of_subtype_iff (fun _ => by simp) (w j).val 4 (by decide))
  · push_neg at hR1
    have hlt1 : ∀ i g, (w i).val g < 1 := fun i g =>
      lt_of_le_of_lt ((w i).antitone (Nat.zero_le g.val)) (hR1 i)
    have hm10 : 10 ≤ m := (w 0).card_ge_two_mul_of_lt_one (hlt1 0)
    by_cases hR2 : ∃ i : Fin 4, 1 ≤ (w i).val ⟨4, by omega⟩ + (w i).val ⟨5, by omega⟩
    · obtain ⟨i0, hi0⟩ := hR2
      let g4 : Fin m := ⟨4, by omega⟩
      let g5 : Fin m := ⟨5, by omega⟩
      have hg45 : g4 ≠ g5 := by simp [g4, g5, Fin.ext_iff]
      refine reduce_one_agent (by decide) mms_3_of_4 w i0 {g4, g5}
        (by unfold bundleVal; rw [Finset.sum_pair hg45]; exact hi0) ?_
      intro j _
      have hp2 : (w j).val g4 + (w j).val g5 ≤ 1 := (w j).pigeonhole_two (by decide) (by omega)
      have h := (w j).mms_sdiff_pair_ge_one (by decide) g4 g5 hg45 hp2
      exact h.trans (mms_le_of_subtype_iff (fun _ => by simp [not_or]) (w j).val 4 (by decide))
    · push_neg at hR2
      -- Agent `0` builds 4 single-balanced bundles via `lpt_four_of_five`!
      obtain ⟨B, hBpart, hBsb, hBval⟩ := lpt_four_of_five (w 0) (hlt1 0) (fun _ => hR2 0)
      let acc : Fin 4 → Fin 4 → Prop := fun a j => 1 ≤ bundleVal (w a).val (B j)
      obtain ⟨S, f, _, h0S, hfinj, hfacc, hfnacc⟩ :=
        envy_free_matching Finset.univ Finset.univ acc (0 : Fin 4) (Finset.mem_univ 0)
          (fun j _ => hBval j) le_rfl
      by_cases hSall : S = Finset.univ
      · refine ⟨fun i => B (f i), ⟨?_, ?_⟩, fun i => (hfacc i (hSall ▸ Finset.mem_univ i)).2⟩
        · intro a b hab
          exact hBpart.1 _ _ (fun h => hab (hfinj (hSall ▸ Finset.mem_univ a) (hSall ▸ Finset.mem_univ b) h))
        · have hf_surj : Finset.univ.image f = (Finset.univ : Finset (Fin 4)) := by
            apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            rw [Finset.card_image_of_injOn (hSall ▸ hfinj)]
          rw [← hBpart.2]
          ext g
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, hga⟩; exact ⟨f a, hga⟩
          · rintro ⟨j, hgj⟩
            have hj : j ∈ Finset.univ.image f := hf_surj.symm ▸ Finset.mem_univ j
            rcases Finset.mem_image.mp hj with ⟨a, _, rfl⟩
            exact ⟨a, hgj⟩
      · -- `r = 4 - |S| ∈ {1, 2, 3}` remaining agents: apply `single_balanced_loop`!
        let A' := Finset.univ \ S
        let removed := S.biUnion (fun a => B (f a))
        let M' := Finset.univ \ removed
        have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
        have hSlt : S.card < 4 := by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSall⟩)
          simpa using this
        have hA'card : A'.card = 4 - S.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S)]; simp
        have hH'card : (M'.filter (fun g : Fin m => g.val < 4)).card = A'.card := by
          let H := Finset.univ.filter (fun g : Fin m => g.val < 4)
          have hHcard : H.card = 4 := by
            have hbij : H = (Finset.range 4).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
              ext g; simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, true_and, Subtype.exists]
              exact ⟨fun h => ⟨g.val, Finset.mem_range.mpr h, Fin.ext rfl⟩,
                     fun ⟨k, hk, h⟩ => h ▸ Finset.mem_range.mp hk⟩
            rw [hbij, Finset.card_image_of_injective]
            · simp
            · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
          have hM'H : M'.filter (fun g : Fin m => g.val < 4) = H \ (removed ∩ H) := by
            ext g; simp [M', H]; tauto
          rw [hM'H, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right]
          have hremH : (removed ∩ H).card = S.card := by
            have heq : removed ∩ H = S.biUnion (fun a => B (f a) ∩ H) := by
              ext g; simp only [Finset.mem_inter, Finset.mem_biUnion, removed]
              exact ⟨fun ⟨⟨a, ha, hga⟩, hgH⟩ => ⟨a, ha, hga, hgH⟩, fun ⟨a, ha, hga, hgH⟩ => ⟨⟨a, ha, hga⟩, hgH⟩⟩
            rw [heq, Finset.card_biUnion]
            · simp [H, hBsb]
            · intro a ha b hb hab
              exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
                (hBpart.1 _ _ (fun h => hab (hfinj ha hb h)))
          rw [hHcard, hremH, hA'card]
        have hM'val : ∀ a ∈ A', (A'.card : ℝ) + 1 < bundleVal (w a).val M' := by
          intro a ha
          have hsum_rem : bundleVal (w a).val removed < (S.card : ℝ) := by
            unfold bundleVal
            rw [Finset.sum_biUnion (fun x hx y hy hxy => hBpart.1 _ _ (fun h => hxy (hfinj hx hy h)))]
            calc ∑ x ∈ S, bundleVal (w a).val (B (f x))
                < ∑ _x ∈ S, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty ⟨0, h0S⟩ (fun x hx => not_le.mp (hfnacc a ha x hx))
              _ = (S.card : ℝ) := by simp
          have htot : bundleVal (w a).val M' + bundleVal (w a).val removed = 5 := by
            unfold bundleVal
            rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
            simpa using (w a).total_val
          have hcast : (A'.card : ℝ) + (S.card : ℝ) = 4 := by
            have : A'.card + S.card = 4 := by omega
            exact_mod_cast this
          linarith
        obtain ⟨alloc', hdisj', hunion', hval'⟩ :=
          single_balanced_loop (by decide) (by omega) w hR1 hR2 A'.card (by omega) (by omega)
            A' M' rfl hH'card hM'val
        let A : Fin 4 → Finset (Fin m) := fun i => if i ∈ S then B (f i) else alloc' i
        refine ⟨A, ⟨?_, ?_⟩, ?_⟩
        · intro a b hab
          by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
          · simp only [A, ha, hb, ↓reduceIte]
            exact hBpart.1 _ _ (fun h => hab (hfinj ha hb h))
          · simp only [A, ha, hb, ↓reduceIte]
            have hb' : b ∈ A' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
            have hsub_b : alloc' b ⊆ M' := by rw [← hunion']; exact Finset.subset_biUnion_of_mem alloc' hb'
            exact Disjoint.mono (Finset.subset_biUnion_of_mem (fun x => B (f x)) ha) hsub_b Finset.disjoint_sdiff
          · simp only [A, ha, hb, ↓reduceIte]
            have ha' : a ∈ A' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
            have hsub_a : alloc' a ⊆ M' := by rw [← hunion']; exact Finset.subset_biUnion_of_mem alloc' ha'
            exact Disjoint.mono hsub_a (Finset.subset_biUnion_of_mem (fun x => B (f x)) hb) Finset.sdiff_disjoint
          · simp only [A, ha, hb, ↓reduceIte]
            exact hdisj' a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
              b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩) hab
        · ext g; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, A]
          by_cases hgr : g ∈ removed
          · rcases Finset.mem_biUnion.mp hgr with ⟨a, haS, hga⟩
            exact ⟨a, by simp [haS, hga]⟩
          · have hgM' : g ∈ M' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hgr⟩
            rw [← hunion'] at hgM'
            rcases Finset.mem_biUnion.mp hgM' with ⟨a, haA', hga⟩
            exact ⟨a, by simp [(Finset.mem_sdiff.mp haA').2, hga]⟩
        · intro i
          by_cases hi : i ∈ S
          · simp only [A, hi, ↓reduceIte]; exact (hfacc i hi).2
          · simp only [A, hi, ↓reduceIte]; exact hval' i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)

end OrdinalMMS5
