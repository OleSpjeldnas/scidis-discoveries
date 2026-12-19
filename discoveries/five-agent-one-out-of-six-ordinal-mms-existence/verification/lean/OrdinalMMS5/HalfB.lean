import OrdinalMMS5.Defs
import OrdinalMMS5.BaseCases

namespace OrdinalMMS5

open Finset BigOperators

/-! ## Cell-Assignment Helpers for `UnitWitness` -/

/-- The unique MMS cell containing item `g`. -/
noncomputable def UnitWitness.cellOf {m d : ℕ} (w : UnitWitness m d) (g : Fin m) : Fin d :=
  Classical.choose (Finset.mem_biUnion.mp (by rw [w.cell_part.2]; exact Finset.mem_univ g))

lemma UnitWitness.mem_cellOf {m d : ℕ} (w : UnitWitness m d) (g : Fin m) :
    g ∈ w.cell (w.cellOf g) :=
  (Classical.choose_spec (Finset.mem_biUnion.mp (by rw [w.cell_part.2]; exact Finset.mem_univ g))).2

lemma UnitWitness.cellOf_eq_of_mem {m d : ℕ} (w : UnitWitness m d) {g : Fin m} {c : Fin d}
    (hg : g ∈ w.cell c) : w.cellOf g = c := by
  by_contra hne
  exact Finset.disjoint_left.mp (w.cell_part.1 (w.cellOf g) c hne) (w.mem_cellOf g) hg

lemma UnitWitness.sum_univ {m d : ℕ} (w : UnitWitness m d) :
    bundleVal w.val Finset.univ = (d : ℝ) := by
  unfold bundleVal
  rw [← w.cell_part.2, Finset.sum_biUnion (fun i _ j _ hij => w.cell_part.1 i j hij)]
  have h1 : ∀ c : Fin d, ∑ g ∈ w.cell c, w.val g = 1 := fun c => w.cell_val c
  simp [h1]

lemma UnitWitness.sum_pair_le_one_of_same_cell {m d : ℕ} (w : UnitWitness m d)
    {a b : Fin m} (hab : a ≠ b) (hc : w.cellOf a = w.cellOf b) :
    w.val a + w.val b ≤ 1 := by
  have hsub : ({a, b} : Finset (Fin m)) ⊆ w.cell (w.cellOf a) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | hx
    · rw [h]; exact w.mem_cellOf a
    · rw [Finset.mem_singleton.mp hx, hc]; exact w.mem_cellOf b
  calc w.val a + w.val b = ∑ x ∈ ({a, b} : Finset (Fin m)), w.val x := by
        rw [Finset.sum_pair hab]
    _ ≤ ∑ x ∈ w.cell (w.cellOf a), w.val x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => w.nonneg x)
    _ = 1 := w.cell_val (w.cellOf a)

lemma UnitWitness.sum_triple_le_one_of_same_cell {m d : ℕ} (w : UnitWitness m d)
    {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : w.cellOf a = w.cellOf b) (h2 : w.cellOf a = w.cellOf c) :
    w.val a + w.val b + w.val c ≤ 1 := by
  have hsub : ({a, b, c} : Finset (Fin m)) ⊆ w.cell (w.cellOf a) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | hx
    · rw [h]; exact w.mem_cellOf a
    · rcases Finset.mem_insert.mp hx with h | hx
      · rw [h, h1]; exact w.mem_cellOf b
      · rw [Finset.mem_singleton.mp hx, h2]; exact w.mem_cellOf c
  have hsum : ∑ x ∈ ({a, b, c} : Finset (Fin m)), w.val x = w.val a + w.val b + w.val c := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring
  calc w.val a + w.val b + w.val c
      = ∑ x ∈ ({a, b, c} : Finset (Fin m)), w.val x := hsum.symm
    _ ≤ ∑ x ∈ w.cell (w.cellOf a), w.val x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => w.nonneg x)
    _ = 1 := w.cell_val (w.cellOf a)

/-! ## Structural Predicates for 5 Agents / 6 Cells -/

/-- `H1` is the set of top 5 items `{0, 1, 2, 3, 4}` (0-indexed). -/
def H1 (m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun g : Fin m => g.val < 5)

/-- Structural condition `S1`: all four balanced pairs `(1,8), (2,7), (3,6), (4,5)` have value `< 1`. -/
def IsS1 {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6) : Prop :=
  w.val ⟨1, by omega⟩ + w.val ⟨8, by omega⟩ < 1 ∧
  w.val ⟨2, by omega⟩ + w.val ⟨7, by omega⟩ < 1 ∧
  w.val ⟨3, by omega⟩ + w.val ⟨6, by omega⟩ < 1 ∧
  w.val ⟨4, by omega⟩ + w.val ⟨5, by omega⟩ < 1

/-- Structural condition `S2`: `g_9 + g_10 + g_11 > 1` (0-indexed). -/
def IsS2 {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6) : Prop :=
  1 < w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩

/-- Structural condition `K2`: `{3, 10, 11}` and `{4, 8, 9}` both have value `≥ 1`. -/
def IsK2 {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6) : Prop :=
  1 ≤ w.val ⟨3, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ ∧
  1 ≤ w.val ⟨4, by omega⟩ + w.val ⟨8, by omega⟩ + w.val ⟨9, by omega⟩

lemma isK2_of_isS2 {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6) (h : IsS2 hm w) :
    IsK2 hm w := by
  have h39 : w.val ⟨9, by omega⟩ ≤ w.val ⟨3, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
  have h49 : w.val ⟨9, by omega⟩ ≤ w.val ⟨4, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
  have h810 : w.val ⟨10, by omega⟩ ≤ w.val ⟨8, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
  have h911 : w.val ⟨11, by omega⟩ ≤ w.val ⟨9, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
  unfold IsS2 at h
  exact ⟨by linarith, by linarith⟩

/-- Property `Q+`: `D` contains some item in `{5, ..., 9 - r0}` (0-indexed). -/
def HasPropQ {m : ℕ} (r0 : Fin m) (D : Finset (Fin m)) : Prop :=
  ∃ g ∈ D, 5 ≤ g.val ∧ g.val ≤ 9 - r0.val

/-- The two special 3-element bundles from Half A Case 1: `{3, 10, 11}` or `{4, 8, 9}`. -/
def IsSpecialD3 {m : ℕ} (hm : 12 ≤ m) (D : Finset (Fin m)) : Prop :=
  D = {⟨3, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩} ∨
  D = {⟨4, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩}

/-- Full Property R (produced by Half A Case 1): either `HasPropQ` or `IsSpecialD3`. -/
def HasFullPropR {m : ℕ} (hm : 12 ≤ m) (r0 : Fin m) (D : Finset (Fin m)) : Prop :=
  HasPropQ r0 D ∨ IsSpecialD3 hm D

/-- Almost Property R (produced by Half A Case 2): either `HasFullPropR` or `r0 = 0`. -/
def HasAlmostPropR {m : ℕ} (hm : 12 ≤ m) (r0 : Fin m) (D : Finset (Fin m)) : Prop :=
  HasFullPropR hm r0 D ∨ r0.val = 0

/-! ## Unified Pigeonhole Lemma `pigeonhole_b_three` -/

/-- For `b ≤ 4` and `9 - b ≤ y1 < y2 < y3`, under R1 and R2:
    `w.val b + w.val y1 + w.val y2 + w.val y3 < 2`. -/
lemma pigeonhole_b_three {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6)
    (hR1 : w.val ⟨0, by omega⟩ < 1)
    (hR2 : w.val ⟨5, by omega⟩ + w.val ⟨6, by omega⟩ < 1)
    {b y1 y2 y3 : Fin m} (hb : b.val ≤ 4)
    (hy1 : 9 - b.val ≤ y1.val) (h12 : y1 < y2) (h23 : y2 < y3) :
    w.val b + w.val y1 + w.val y2 + w.val y3 < 2 := by
  have hy1_ge5 : 5 ≤ y1.val := by omega
  have hy2_ge6 : 6 ≤ y2.val := by
    have : y1.val < y2.val := h12; omega
  have hy3_ge7 : 7 ≤ y3.val := by
    have : y2.val < y3.val := h23; omega
  have h12_lt1 : w.val y1 + w.val y2 < 1 := by
    have h1 : w.val y1 ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hy1_ge5)
    have h2 : w.val y2 ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hy2_ge6)
    linarith
  have hy3_lt_half : w.val y3 < 1 / 2 := by
    have h1 : w.val y3 ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
    have h2 : w.val y3 ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
    linarith
  have hb_lt1 : w.val b < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
  let Pb : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => x.val ≤ b.val)
  let Cprev : Finset (Fin 6) := Pb.image w.cellOf
  have hPb_card : Pb.card = b.val + 1 := by
    have hbij : Pb = (Finset.range (b.val + 1)).attach.image (fun x => ⟨x.1, by
        have := Finset.mem_range.mp x.2; omega⟩) := by
      ext g
      simp only [Pb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hg; exact ⟨g.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hg), Fin.ext rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
  -- Case 1: Two elements of `Pb` share a cell -> `w.val b ≤ 1/2`.
  by_cases hcoll : Cprev.card < b.val + 1
  · have hnotinj : ¬ Set.InjOn w.cellOf (Pb : Set (Fin m)) := by
      intro hinj
      have hcard_eq : Cprev.card = Pb.card := Finset.card_image_of_injOn hinj
      omega
    unfold Set.InjOn at hnotinj
    push_neg at hnotinj
    obtain ⟨u, hu, v, hv, hceq, huv⟩ := hnotinj
    simp only [Pb, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have hpair := w.sum_pair_le_one_of_same_cell huv hceq
    have hbu : w.val b ≤ w.val u := w.antitone (Fin.mk_le_mk.mpr hu)
    have hbv : w.val b ≤ w.val v := w.antitone (Fin.mk_le_mk.mpr hv)
    linarith
  · -- `Cprev.card = b.val + 1`
    have hCprev_card : Cprev.card = b.val + 1 :=
      le_antisymm (Finset.card_image_le.trans (by omega)) (by omega)
    let Mid : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => b.val < x.val ∧ x.val ≤ 9 - b.val)
    let S : Finset (Fin m) := insert y2 (insert y3 Mid)
    -- Case 2: Some `x ∈ S` falls into `Cprev` -> `w.val b + w.val y3 ≤ 1`.
    by_cases hhit : ∃ x ∈ S, w.cellOf x ∈ Cprev
    · obtain ⟨x, hxS, hxC⟩ := hhit
      obtain ⟨u, huPb, huc⟩ := Finset.mem_image.mp hxC
      simp only [Pb, Finset.mem_filter, Finset.mem_univ, true_and] at huPb
      have hx_gt_b : b.val < x.val := by
        simp only [S, Finset.mem_insert, Mid, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
        rcases hxS with h | h | hxM
        · rw [h]; have : y1.val < y2.val := h12; omega
        · rw [h]; have : y1.val < y2.val := h12; have : y2.val < y3.val := h23; omega
        · exact hxM.1
      have hx_le_y3 : x.val ≤ y3.val := by
        simp only [S, Finset.mem_insert, Mid, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
        rcases hxS with h | h | hxM
        · rw [h]; exact le_of_lt h23
        · rw [h]
        · have : y1.val < y2.val := h12; have : y2.val < y3.val := h23; omega
      have hux : u ≠ x := fun h => by subst h; omega
      have hpair := w.sum_pair_le_one_of_same_cell hux huc
      have hbu : w.val b ≤ w.val u := w.antitone (Fin.mk_le_mk.mpr huPb)
      have hy3x : w.val y3 ≤ w.val x := w.antitone (Fin.mk_le_mk.mpr hx_le_y3)
      linarith
    · -- Case 3: `S` maps into `Finset.univ \ Cprev` (size `5 - b.val`), and `|S| = 2*(5 - b.val) + 1`.
      push_neg at hhit
      have hMid_card : Mid.card = 9 - 2 * b.val := by
        have hbij : Mid = (Finset.Icc (b.val + 1) (9 - b.val)).attach.image
            (fun x => ⟨x.1, by have := (Finset.mem_Icc.mp x.2).2; omega⟩) := by
          ext g
          simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨g.val, ⟨by omega, h2⟩, Fin.ext rfl⟩
          · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨by dsimp; omega, h2⟩
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Nat.card_Icc]; omega
        · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
      have hy2_not_Mid : y2 ∉ Mid := by
        simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le]
        intro _; have : y1.val < y2.val := h12; omega
      have hy3_not_Mid : y3 ∉ Mid := by
        simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le]
        intro _; have : y1.val < y2.val := h12; have : y2.val < y3.val := h23; omega
      have hScard : S.card = 2 * (5 - b.val) + 1 := by
        have h23ne : y2 ≠ y3 := ne_of_lt h23
        have hy2_not : y2 ∉ insert y3 Mid := by
          simp [Finset.mem_insert, h23ne, hy2_not_Mid]
        rw [Finset.card_insert_of_notMem hy2_not, Finset.card_insert_of_notMem hy3_not_Mid, hMid_card]
        omega
      let Crem : Finset (Fin 6) := Finset.univ \ Cprev
      have hCrem_card : Crem.card = 5 - b.val := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hCprev_card]
        omega
      have hsum_cells : ∑ c ∈ Crem, (S ∩ w.cell c).card = S.card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_inter]
          constructor
          · rintro ⟨c, _, hxS, _⟩; exact hxS
          · intro hxS
            refine ⟨w.cellOf x, ?_, hxS, w.mem_cellOf x⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hhit x hxS⟩
        · intro c1 _ c2 _ hne
          exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (w.cell_part.1 c1 c2 hne)
      have hex3 : ∃ c ∈ Crem, 3 ≤ (S ∩ w.cell c).card := by
        by_contra hall
        push_neg at hall
        have hle : ∑ c ∈ Crem, (S ∩ w.cell c).card ≤ ∑ _c ∈ Crem, 2 :=
          Finset.sum_le_sum (fun c hc => Nat.lt_succ_iff.mp (hall c hc))
        rw [hsum_cells, Finset.sum_const, smul_eq_mul, hCrem_card, hScard] at hle
        omega
      obtain ⟨c, _, hc3⟩ := hex3
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hc3
      let L := T.sort (· ≤ ·)
      have hLlen : L.length = 3 := by rw [Finset.length_sort]; exact hTcard
      have hLnd : L.Nodup := Finset.sort_nodup _ _
      have hLsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      rcases List.length_eq_three.mp hLlen with ⟨u1, u2, u3, hLeq⟩
      rw [hLeq] at hLnd hLsorted
      have hu1T : u1 ∈ T := (Finset.mem_sort (· ≤ ·)).mp (by change u1 ∈ L; rw [hLeq]; simp)
      have hu2T : u2 ∈ T := (Finset.mem_sort (· ≤ ·)).mp (by change u2 ∈ L; rw [hLeq]; simp)
      have hu3T : u3 ∈ T := (Finset.mem_sort (· ≤ ·)).mp (by change u3 ∈ L; rw [hLeq]; simp)
      have h12ne : u1 ≠ u2 := by simp [List.nodup_cons] at hLnd; exact hLnd.1.1
      have h13ne : u1 ≠ u3 := by simp [List.nodup_cons] at hLnd; exact hLnd.1.2
      have h23ne : u2 ≠ u3 := by simp [List.nodup_cons] at hLnd; exact hLnd.2
      have h12le : u1 ≤ u2 := by simp [List.pairwise_cons] at hLsorted; exact hLsorted.1.1
      have h23le : u2 ≤ u3 := by simp [List.pairwise_cons] at hLsorted; exact hLsorted.2
      have h12lt : u1 < u2 := lt_of_le_of_ne h12le h12ne
      have h23lt : u2 < u3 := lt_of_le_of_ne h23le h23ne
      have hu1I := Finset.mem_inter.mp (hTsub hu1T)
      have hu2I := Finset.mem_inter.mp (hTsub hu2T)
      have hu3I := Finset.mem_inter.mp (hTsub hu3T)
      have htriple : w.val u1 + w.val u2 + w.val u3 ≤ 1 := by
        have hc1 := w.cellOf_eq_of_mem hu1I.2
        have hc2 := w.cellOf_eq_of_mem hu2I.2
        have hc3' := w.cellOf_eq_of_mem hu3I.2
        exact w.sum_triple_le_one_of_same_cell h12ne h13ne h23ne (hc1.trans hc2.symm) (hc1.trans hc3'.symm)
      -- Every element of `S` is either `≤ 9 - b.val`, or `= y2`, or `= y3`.
      -- Since `u1 < u2 < u3` are in `S`, we have `u1 ≤ y1`, `u2 ≤ y2`, `u3 ≤ y3`!
      have hle_y3 : ∀ x ∈ S, x ≤ y3 := by
        intro x hx
        simp only [S, Finset.mem_insert, Mid, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with rfl | rfl | hxM
        · exact le_of_lt h23
        · exact le_rfl
        · have : y1.val < y2.val := h12; have : y2.val < y3.val := h23
          exact Fin.mk_le_mk.mpr (by omega)
      have hu3_le : u3 ≤ y3 := hle_y3 u3 hu3I.1
      have hu2_le : u2 ≤ y2 := by
        have hx := hu2I.1
        simp only [S, Finset.mem_insert, Mid, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with rfl | rfl | hxM
        · exact le_rfl
        · exact absurd (lt_of_lt_of_le h23lt hu3_le) (lt_irrefl _)
        · have : y1.val < y2.val := h12
          exact Fin.mk_le_mk.mpr (by omega)
      have hu1_le : u1 ≤ y1 := by
        have hx := hu1I.1
        simp only [S, Finset.mem_insert, Mid, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with rfl | rfl | hxM
        · exact absurd (lt_of_lt_of_le h12lt hu2_le) (lt_irrefl _)
        · exact absurd (lt_of_lt_of_le (lt_trans h12lt h23lt) hu3_le) (lt_irrefl _)
        · exact Fin.mk_le_mk.mpr (by omega)
      have hv1 : w.val y1 ≤ w.val u1 := w.antitone hu1_le
      have hv2 : w.val y2 ≤ w.val u2 := w.antitone hu2_le
      have hv3 : w.val y3 ≤ w.val u3 := w.antitone hu3_le
      linarith

/-! ## Pool Cardinality Bound (`4 ≤ P.card`) -/

/-- Under R1, R2, `D ∩ H1 = {r0}`, `v(D) < 1`, and `(r0.val < 4 ∨ ⟨5, _⟩ ∈ D)`,
    the remaining non-anchor pool `P = (univ \ D) \ H1` has cardinality at least 4. -/
lemma card_pool_ge_four {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6)
    (hR1 : w.val ⟨0, by omega⟩ < 1)
    (hR2 : w.val ⟨5, by omega⟩ + w.val ⟨6, by omega⟩ < 1)
    (D : Finset (Fin m)) (r0 : Fin m) (hr0 : r0.val < 5)
    (hDH1 : D ∩ H1 m = {r0})
    (hDv : bundleVal w.val D < 1)
    (hcond : r0.val < 4 ∨ (⟨5, by omega⟩ : Fin m) ∈ D) :
    4 ≤ ((Finset.univ \ D) \ H1 m).card := by
  set P : Finset (Fin m) := (Finset.univ \ D) \ H1 m
  set A : Finset (Fin m) := H1 m \ {r0}
  have hr0_H1 : r0 ∈ H1 m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩
  have hr0_D : r0 ∈ D := (Finset.mem_inter.mp (by rw [hDH1]; simp)).1
  have hH1_card : (H1 m).card = 5 := by
    have hbij : H1 m = (Finset.range 5).attach.image (fun x => ⟨x.1, by
        have := Finset.mem_range.mp x.2; omega⟩) := by
      ext g
      simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · intro hg; exact ⟨g.val, hg, Fin.ext rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact hk
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
  have hA_card : A.card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hr0_H1), hH1_card, Finset.card_singleton]
  have hAP_disj : Disjoint A P := by
    rw [Finset.disjoint_left]
    intro x hxA hxP
    exact (Finset.mem_sdiff.mp hxP).2 (Finset.mem_sdiff.mp hxA).1
  have hAP_union : A ∪ P = Finset.univ \ D := by
    ext x
    simp only [Finset.mem_union, A, P, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro (⟨hxH1, hxr0⟩ | ⟨hxD, _⟩)
      · intro hxD
        have hxI : x ∈ D ∩ H1 m := Finset.mem_inter.mpr ⟨hxD, hxH1⟩
        rw [hDH1, Finset.mem_singleton] at hxI
        exact hxr0 hxI
      · exact hxD
    · intro hxD
      by_cases hxH1 : x ∈ H1 m
      · refine Or.inl ⟨hxH1, ?_⟩
        intro hxr0; subst hxr0; exact hxD hr0_D
      · exact Or.inr ⟨hxD, hxH1⟩
  have hM'_val : 5 < bundleVal w.val A + bundleVal w.val P := by
    have h1 : bundleVal w.val (A ∪ P) = bundleVal w.val A + bundleVal w.val P :=
      Finset.sum_union hAP_disj
    have h2 : bundleVal w.val (Finset.univ \ D) + bundleVal w.val D = 6 := by
      have := Finset.sum_sdiff (Finset.subset_univ D) (f := w.val)
      have hu : bundleVal w.val Finset.univ = 6 := by simpa using w.sum_univ
      unfold bundleVal at *
      linarith
    rw [hAP_union] at h1
    linarith
  have hA_lt4 : bundleVal w.val A < 4 := by
    have hlt : ∀ x ∈ A, w.val x < 1 := fun x _ =>
      lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    calc bundleVal w.val A < ∑ _x ∈ A, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hAne hlt
      _ = 4 := by simp [hA_card]
  have hP_gt1 : 1 < bundleVal w.val P := by linarith
  by_contra hlt4
  push_neg at hlt4
  -- Every `x ∈ P` has `x.val ≥ 5`, so `w.val x < 1/2` if `x ≥ 6`, and any 2 items of `P` sum `< 1`.
  have hP_ge5 : ∀ x ∈ P, 5 ≤ x.val := by
    intro x hx
    have hxH1 : x ∉ H1 m := (Finset.mem_sdiff.mp hx).2
    simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hxH1
    exact hxH1
  -- So `|P| ≥ 3` (since `|P| ≤ 2` gives `v(P) ≤ w.val 5 + w.val 6 < 1`).
  have hP_eq3 : P.card = 3 := by
    by_contra hne3
    rcases (by omega : P.card = 0 ∨ P.card = 1 ∨ P.card = 2) with hcard0 | hcard1 | hcard2
    · simp [Finset.card_eq_zero.mp hcard0, bundleVal] at hP_gt1; linarith
    · obtain ⟨x, hPeq⟩ := Finset.card_eq_one.mp hcard1
      have hsum : bundleVal w.val P = w.val x := by unfold bundleVal; rw [hPeq, Finset.sum_singleton]
      have hx_lt1 : w.val x < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
      linarith
    · obtain ⟨x, y, hxy, hPeq⟩ := Finset.card_eq_two.mp hcard2
      have hx5 := hP_ge5 x (by rw [hPeq]; simp)
      have hy5 := hP_ge5 y (by rw [hPeq]; simp)
      have hsum : bundleVal w.val P = w.val x + w.val y := by
        unfold bundleVal; rw [hPeq, Finset.sum_pair hxy]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
      · have hx' : w.val x ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hx5)
        have hy' : w.val y ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
        linarith
      · have hy' : w.val y ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hy5)
        have hx' : w.val x ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
        linarith
  -- Sort `P` into `p0 < p1 < p2`.
  let LP := P.sort (· ≤ ·)
  have hLPlen : LP.length = 3 := by rw [Finset.length_sort]; exact hP_eq3
  have hLPnd : LP.Nodup := Finset.sort_nodup _ _
  have hLPsorted : LP.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  rcases List.length_eq_three.mp hLPlen with ⟨p0, p1, p2, hLPeq⟩
  rw [hLPeq] at hLPnd hLPsorted
  have hp0P : p0 ∈ P := (Finset.mem_sort (· ≤ ·)).mp (by change p0 ∈ LP; rw [hLPeq]; simp)
  have hp1P : p1 ∈ P := (Finset.mem_sort (· ≤ ·)).mp (by change p1 ∈ LP; rw [hLPeq]; simp)
  have hp2P : p2 ∈ P := (Finset.mem_sort (· ≤ ·)).mp (by change p2 ∈ LP; rw [hLPeq]; simp)
  have h01ne : p0 ≠ p1 := by simp [List.nodup_cons] at hLPnd; exact hLPnd.1.1
  have h02ne : p0 ≠ p2 := by simp [List.nodup_cons] at hLPnd; exact hLPnd.1.2
  have h12ne : p1 ≠ p2 := by simp [List.nodup_cons] at hLPnd; exact hLPnd.2
  have h01le : p0 ≤ p1 := by simp [List.pairwise_cons] at hLPsorted; exact hLPsorted.1.1
  have h12le : p1 ≤ p2 := by simp [List.pairwise_cons] at hLPsorted; exact hLPsorted.2
  have h01lt : p0 < p1 := lt_of_le_of_ne h01le h01ne
  have h12lt : p1 < p2 := lt_of_le_of_ne h12le h12ne
  have hPeq : P = {p0, p1, p2} := by
    ext x
    rw [← Finset.mem_sort (· ≤ ·)]
    change x ∈ LP ↔ _
    rw [hLPeq]
    simp
  have hPsum : bundleVal w.val P = w.val p0 + w.val p1 + w.val p2 := by
    unfold bundleVal
    rw [hPeq, Finset.sum_insert (by simp [h01ne, h02ne]), Finset.sum_pair h12ne]; ring
  have hp0_ge5 : 5 ≤ p0.val := hP_ge5 p0 hp0P
  have hp1_ge6 : 6 ≤ p1.val := by have : p0.val < p1.val := h01lt; omega
  have hp2_ge7 : 7 ≤ p2.val := by have : p1.val < p2.val := h12lt; omega
  have hp01_lt1 : w.val p0 + w.val p1 < 1 := by
    have h1 : w.val p0 ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hp0_ge5)
    have h2 : w.val p1 ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hp1_ge6)
    linarith
  have hp12_lt1 : w.val p1 + w.val p2 < 1 := by
    have h1 : w.val p1 ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
    have h2 : w.val p2 ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
    linarith
  have hp2_lt_half : w.val p2 < 1 / 2 := by
    have h1 : w.val p2 ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
    have h2 : w.val p2 ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
    linarith
  -- Step 1: All 4 elements of `A` are in 4 distinct cells (`CA = A.image w.cellOf`, `CA.card = 4`).
  let CA : Finset (Fin 6) := A.image w.cellOf
  have hCA_card : CA.card = 4 := by
    by_contra hne4
    have hlt4' : CA.card < 4 := lt_of_le_of_ne (Finset.card_image_le.trans (by omega)) hne4
    have hnotinj : ¬ Set.InjOn w.cellOf (A : Set (Fin m)) := by
      intro hinj; have hcard_eq : CA.card = A.card := Finset.card_image_of_injOn hinj; omega
    unfold Set.InjOn at hnotinj
    push_neg at hnotinj
    obtain ⟨u, hu, v, hv, hceq, huv⟩ := hnotinj
    have hpair := w.sum_pair_le_one_of_same_cell huv hceq
    have hA_le3 : bundleVal w.val A ≤ 3 := by
      have hsub : ({u, v} : Finset (Fin m)) ⊆ A := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hu
        · rw [Finset.mem_singleton.mp hx]; exact hv
      have hsplit := Finset.sum_sdiff hsub (f := w.val)
      have hcard_rem : (A \ {u, v}).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hA_card, Finset.card_pair huv]
      have hrem_le2 : ∑ x ∈ A \ {u, v}, w.val x ≤ 2 := by
        calc ∑ x ∈ A \ {u, v}, w.val x ≤ ∑ _x ∈ A \ {u, v}, (1 : ℝ) :=
              Finset.sum_le_sum (fun x _ => w.val_le_one x)
          _ = 2 := by simp [hcard_rem]
      have huv_sum : ∑ x ∈ ({u, v} : Finset (Fin m)), w.val x = w.val u + w.val v :=
        Finset.sum_pair huv
      unfold bundleVal; linarith
    linarith
  -- Step 2: Helper: any `z ∉ A` with `w.val p0 ≤ w.val z` cannot have `w.cellOf z ∈ CA`.
  have hnot_CA : ∀ z : Fin m, z ∉ A → w.val p0 ≤ w.val z → w.cellOf z ∉ CA := by
    intro z hzA hzp0 hzCA
    obtain ⟨a, haA, hac⟩ := Finset.mem_image.mp hzCA
    have haz : a ≠ z := fun h => hzA (h ▸ haA)
    have hpair := w.sum_pair_le_one_of_same_cell haz hac
    have hA_erase : bundleVal w.val (A.erase a) < 3 := by
      have hcard_e : (A.erase a).card = 3 := by rw [Finset.card_erase_of_mem haA, hA_card]
      have hne_e : (A.erase a).Nonempty := Finset.card_pos.mp (by omega)
      calc bundleVal w.val (A.erase a) < ∑ _x ∈ A.erase a, (1 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hne_e (fun x _ => lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1)
        _ = 3 := by simp [hcard_e]
    have hAsplit : bundleVal w.val A = w.val a + bundleVal w.val (A.erase a) := by
      unfold bundleVal; rw [Finset.add_sum_erase _ _ haA]
    linarith
  -- Also none of `p0, p1, p2` can be in `CA`.
  have hp_not_CA : ∀ p ∈ P, w.cellOf p ∉ CA := by
    intro p hpP hpCA
    obtain ⟨a, haA, hac⟩ := Finset.mem_image.mp hpCA
    have hap : a ≠ p := fun h => Finset.disjoint_left.mp hAP_disj haA (h ▸ hpP)
    have hpair := w.sum_pair_le_one_of_same_cell hap hac
    have hA_erase : bundleVal w.val (A.erase a) < 3 := by
      have hcard_e : (A.erase a).card = 3 := by rw [Finset.card_erase_of_mem haA, hA_card]
      have hne_e : (A.erase a).Nonempty := Finset.card_pos.mp (by omega)
      calc bundleVal w.val (A.erase a) < ∑ _x ∈ A.erase a, (1 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hne_e (fun x _ => lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1)
        _ = 3 := by simp [hcard_e]
    have hAsplit : bundleVal w.val A = w.val a + bundleVal w.val (A.erase a) := by
      unfold bundleVal; rw [Finset.add_sum_erase _ _ haA]
    have hPrem_lt1 : bundleVal w.val (P.erase p) < 1 := by
      have hcard_e : (P.erase p).card = 2 := by rw [Finset.card_erase_of_mem hpP, hP_eq3]
      obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hcard_e
      have hx5 := hP_ge5 x (Finset.erase_subset p P (by rw [heq]; simp))
      have hy5 := hP_ge5 y (Finset.erase_subset p P (by rw [heq]; simp))
      have hsum : bundleVal w.val (P.erase p) = w.val x + w.val y := by
        unfold bundleVal; rw [heq, Finset.sum_pair hxy]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
      · have h1 : w.val x ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hx5)
        have h2 : w.val y ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
        linarith
      · have h1 : w.val y ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hy5)
        have h2 : w.val x ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
        linarith
    have hPsplit : bundleVal w.val P = w.val p + bundleVal w.val (P.erase p) := by
      unfold bundleVal; rw [Finset.add_sum_erase _ _ hpP]
    linarith
  -- Thus `{r0, p0, p1, p2}` all map into `Crem = Finset.univ \ CA` (card = 2).
  have hr0_not_A : r0 ∉ A := by simp [A]
  have hr0_ge_p0 : w.val p0 ≤ w.val r0 := w.antitone (Fin.mk_le_mk.mpr (by omega))
  have hr0_not_CA : w.cellOf r0 ∉ CA := hnot_CA r0 hr0_not_A hr0_ge_p0
  let Crem : Finset (Fin 6) := Finset.univ \ CA
  have hCrem_card : Crem.card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hCA_card]
  rcases hcond with hr0_lt4 | h5D
  · -- `r0.val < 4`: `w.val r0 + bundleVal w.val P ≤ 2`, and `bundleVal w.val A < r0.val + (4 - r0.val) * w.val r0`.
    have hr0P_le2 : w.val r0 + bundleVal w.val P ≤ 2 := by
      have hsub : insert r0 P ⊆ Crem.biUnion w.cell := by
        intro x hx
        rw [Finset.mem_biUnion]
        refine ⟨w.cellOf x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, w.mem_cellOf x⟩
        rcases Finset.mem_insert.mp hx with rfl | hxP
        · exact hr0_not_CA
        · exact hp_not_CA x hxP
      have hr0_not_P : r0 ∉ P := fun h => (Finset.mem_sdiff.mp h).2 hr0_H1
      calc w.val r0 + bundleVal w.val P
          = ∑ x ∈ insert r0 P, w.val x := by unfold bundleVal; rw [Finset.sum_insert hr0_not_P]
        _ ≤ ∑ x ∈ Crem.biUnion w.cell, w.val x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => w.nonneg x)
        _ = ∑ c ∈ Crem, ∑ x ∈ w.cell c, w.val x :=
            Finset.sum_biUnion (fun i _ j _ hij => w.cell_part.1 i j hij)
        _ = ∑ _c ∈ Crem, (1 : ℝ) := Finset.sum_congr rfl (fun c _ => w.cell_val c)
        _ = 2 := by simp [hCrem_card]
    -- Split `A` into `A_lt = {x ∈ A | x.val < r0.val}` (size `r0.val`) and `A_gt = {x ∈ A | r0.val < x.val}` (size `4 - r0.val`).
    let Alt := A.filter (fun x : Fin m => x.val < r0.val)
    let Agt := A.filter (fun x : Fin m => ¬ x.val < r0.val)
    have hAlt_card : Alt.card = r0.val := by
      have hbij : Alt = (Finset.range r0.val).attach.image (fun x => ⟨x.1, by
          have := Finset.mem_range.mp x.2; omega⟩) := by
        ext g
        simp only [Alt, A, H1, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_singleton, Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, _⟩, hlt⟩; exact ⟨g.val, hlt, Fin.ext rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact ⟨⟨by dsimp; omega, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩, hk⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
    have hAgt_card : Agt.card = 4 - r0.val := by
      have hadd := Finset.card_filter_add_card_filter_not (s := A) (p := fun x : Fin m => x.val < r0.val)
      change Alt.card + Agt.card = A.card at hadd
      omega
    have hAlt_le : bundleVal w.val Alt ≤ (r0.val : ℝ) := by
      calc bundleVal w.val Alt ≤ ∑ _x ∈ Alt, (1 : ℝ) :=
            Finset.sum_le_sum (fun x _ => w.val_le_one x)
        _ = (r0.val : ℝ) := by simp [hAlt_card]
    have hAgt_le : bundleVal w.val Agt ≤ ((4 - r0.val : ℕ) : ℝ) * w.val r0 := by
      calc bundleVal w.val Agt ≤ ∑ _x ∈ Agt, w.val r0 := by
            apply Finset.sum_le_sum
            intro x hx
            simp only [Agt, Finset.mem_filter, not_lt] at hx
            exact w.antitone (Fin.mk_le_mk.mpr hx.2)
        _ = ((4 - r0.val : ℕ) : ℝ) * w.val r0 := by simp [hAgt_card]
    have hAsplit : bundleVal w.val A = bundleVal w.val Alt + bundleVal w.val Agt := by
      unfold bundleVal
      exact (Finset.sum_filter_add_sum_filter_not A (fun x : Fin m => x.val < r0.val) w.val).symm
    have hcast : ((4 - r0.val : ℕ) : ℝ) = 4 - (r0.val : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hr0_nat : (r0.val : ℝ) ≤ 3 := by exact_mod_cast (by omega : r0.val ≤ 3)
    have h3sub : (0 : ℝ) ≤ 3 - (r0.val : ℝ) := by linarith
    -- `5 < A + P ≤ r0 + (4 - r0) * w.val r0 + P ≤ r0 + (4 - r0) * (2 - P) + P = 8 - r0 - (3 - r0) * P < 8 - r0 - (3 - r0) = 5`!
    nlinarith
  · -- `⟨5, _⟩ ∈ D`: `{r0, ⟨5, _⟩, p0, p1, p2}` has 5 distinct items all in `Crem` (2 cells)!
    let g5 : Fin m := ⟨5, by omega⟩
    have hg5_not_A : g5 ∉ A := by
      simp only [A, H1, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, g5]; omega
    have hg5_ge_p0 : w.val p0 ≤ w.val g5 := w.antitone (Fin.mk_le_mk.mpr hp0_ge5)
    have hg5_not_CA : w.cellOf g5 ∉ CA := hnot_CA g5 hg5_not_A hg5_ge_p0
    let Q : Finset (Fin m) := insert r0 (insert g5 P)
    have hg5_not_P : g5 ∉ P := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 h5D
    have hr0_not_P : r0 ∉ P := fun h => (Finset.mem_sdiff.mp h).2 hr0_H1
    have hr0_ne_g5 : r0 ≠ g5 := fun h => by have := congrArg Fin.val h; dsimp [g5] at this; omega
    have hQcard : Q.card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hr0_ne_g5, hr0_not_P]),
        Finset.card_insert_of_notMem hg5_not_P, hP_eq3]
    have hsum_cells : ∑ c ∈ Crem, (Q ∩ w.cell c).card = 5 := by
      rw [← Finset.card_biUnion]
      · rw [← hQcard]; congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · rintro ⟨c, _, hxQ, _⟩; exact hxQ
        · intro hxQ
          refine ⟨w.cellOf x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hxQ, w.mem_cellOf x⟩
          simp only [Q, Finset.mem_insert] at hxQ
          rcases hxQ with rfl | rfl | hxP
          · exact hr0_not_CA
          · exact hg5_not_CA
          · exact hp_not_CA x hxP
      · intro c1 _ c2 _ hne
        exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (w.cell_part.1 c1 c2 hne)
    have hex3 : ∃ c ∈ Crem, 3 ≤ (Q ∩ w.cell c).card := by
      by_contra hall; push_neg at hall
      have hle : ∑ c ∈ Crem, (Q ∩ w.cell c).card ≤ ∑ _c ∈ Crem, 2 :=
        Finset.sum_le_sum (fun c hc => Nat.lt_succ_iff.mp (hall c hc))
      rw [hsum_cells, Finset.sum_const, smul_eq_mul, hCrem_card] at hle
      omega
    obtain ⟨c, _, hc3⟩ := hex3
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hc3
    let L := T.sort (· ≤ ·)
    have hLlen : L.length = 3 := by rw [Finset.length_sort]; exact hTcard
    have hLnd : L.Nodup := Finset.sort_nodup _ _
    have hLsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    rcases List.length_eq_three.mp hLlen with ⟨u1, u2, u3, hLeq⟩
    rw [hLeq] at hLnd hLsorted
    have hu1T : u1 ∈ T := (Finset.mem_sort (· ≤ ·)).mp (by change u1 ∈ L; rw [hLeq]; simp)
    have hu2T : u2 ∈ T := (Finset.mem_sort (· ≤ ·)).mp (by change u2 ∈ L; rw [hLeq]; simp)
    have hu3T : u3 ∈ T := (Finset.mem_sort (· ≤ ·)).mp (by change u3 ∈ L; rw [hLeq]; simp)
    have h12ne : u1 ≠ u2 := by simp [List.nodup_cons] at hLnd; exact hLnd.1.1
    have h13ne : u1 ≠ u3 := by simp [List.nodup_cons] at hLnd; exact hLnd.1.2
    have h23ne : u2 ≠ u3 := by simp [List.nodup_cons] at hLnd; exact hLnd.2
    have hu12lt : u1 < u2 := lt_of_le_of_ne (by simp [List.pairwise_cons] at hLsorted; exact hLsorted.1.1) h12ne
    have hu23lt : u2 < u3 := lt_of_le_of_ne (by simp [List.pairwise_cons] at hLsorted; exact hLsorted.2) h23ne
    have hu1I := Finset.mem_inter.mp (hTsub hu1T)
    have hu2I := Finset.mem_inter.mp (hTsub hu2T)
    have hu3I := Finset.mem_inter.mp (hTsub hu3T)
    have htriple : w.val u1 + w.val u2 + w.val u3 ≤ 1 := by
      have hc1 := w.cellOf_eq_of_mem hu1I.2
      have hc2 := w.cellOf_eq_of_mem hu2I.2
      have hc3' := w.cellOf_eq_of_mem hu3I.2
      exact w.sum_triple_le_one_of_same_cell h12ne h13ne h23ne (hc1.trans hc2.symm) (hc1.trans hc3'.symm)
    -- `Q = {r0, g5, p0, p1, p2}` with `r0 < g5 < p0 < p1 < p2`, so `u1 ≤ p0`, `u2 ≤ p1`, `u3 ≤ p2`!
    have hg5_lt_p0 : g5 < p0 := by
      have hne : p0 ≠ g5 := fun h => hg5_not_P (h ▸ hp0P)
      exact lt_of_le_of_ne (Fin.mk_le_mk.mpr hp0_ge5) (Ne.symm hne)
    have hr0_lt_g5 : r0 < g5 := Fin.mk_lt_mk.mpr hr0
    have hle_p2 : ∀ x ∈ Q, x ≤ p2 := by
      intro x hx
      simp only [Q, hPeq, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h | h
      · rw [h]; exact le_of_lt (lt_trans (lt_trans (lt_trans hr0_lt_g5 hg5_lt_p0) h01lt) h12lt)
      · rw [h]; exact le_of_lt (lt_trans (lt_trans hg5_lt_p0 h01lt) h12lt)
      · rw [h]; exact le_of_lt (lt_trans h01lt h12lt)
      · rw [h]; exact le_of_lt h12lt
      · rw [h]
    have hu3_le : u3 ≤ p2 := hle_p2 u3 hu3I.1
    have hu2_le : u2 ≤ p1 := by
      have hx := hu2I.1
      simp only [Q, hPeq, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h | h
      · rw [h]; exact le_of_lt (lt_trans (lt_trans hr0_lt_g5 hg5_lt_p0) h01lt)
      · rw [h]; exact le_of_lt (lt_trans hg5_lt_p0 h01lt)
      · rw [h]; exact le_of_lt h01lt
      · rw [h]
      · rw [h] at hu23lt; exact absurd (lt_of_lt_of_le hu23lt hu3_le) (lt_irrefl _)
    have hu1_le : u1 ≤ p0 := by
      have hx := hu1I.1
      simp only [Q, hPeq, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h | h
      · rw [h]; exact le_of_lt (lt_trans hr0_lt_g5 hg5_lt_p0)
      · rw [h]; exact le_of_lt hg5_lt_p0
      · rw [h]
      · rw [h] at hu12lt; exact absurd (lt_of_lt_of_le hu12lt hu2_le) (lt_irrefl _)
      · rw [h] at hu12lt; exact absurd (lt_of_lt_of_le (lt_trans hu12lt hu23lt) hu3_le) (lt_irrefl _)
    have hv1 : w.val p0 ≤ w.val u1 := w.antitone hu1_le
    have hv2 : w.val p1 ≤ w.val u2 := w.antitone hu2_le
    have hv3 : w.val p2 ≤ w.val u3 := w.antitone hu3_le
    linarith

/-! ## Reusable Pure-Pair Engine (`algo_B_pure_pair`) -/

/-- Helper: extract the `k`-th smallest element (`k : Fin 4`) of a `Finset (Fin m)` of size `≥ 4`. -/
lemma exists_four_sorted_subset {m : ℕ} (S : Finset (Fin m)) (hcard : 4 ≤ S.card) :
    ∃ p : Fin 4 → Fin m,
      (∀ i : Fin 4, p i ∈ S) ∧
      StrictMono p ∧
      ∀ x ∈ S, (∀ i : Fin 4, x ≠ p i) → p 3 < x := by
  let L := S.sort (· ≤ ·)
  have hLlen : 4 ≤ L.length := by rw [Finset.length_sort]; exact hcard
  have hLnd : L.Nodup := Finset.sort_nodup _ _
  have hLsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  let p : Fin 4 → Fin m := fun i => L[i.val]'(by omega)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i
    have hmem : L[i.val]'(by omega) ∈ L := List.getElem_mem (by omega)
    exact (Finset.mem_sort (· ≤ ·)).mp hmem
  · intro i j hij
    have hle : L[i.val]'(by omega) ≤ L[j.val]'(by omega) :=
      List.pairwise_iff_getElem.mp hLsorted i.val j.val (by omega) (by omega) hij
    have hne : L[i.val]'(by omega) ≠ L[j.val]'(by omega) := fun h => by
      have := List.nodup_iff_injective_getElem.mp hLnd (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) h
      have hval := congrArg Fin.val this
      dsimp at hval
      exact Nat.ne_of_lt hij hval
    exact lt_of_le_of_ne hle hne
  · intro x hxS hne
    have hxL : x ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hxS
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hxL
    have hge4 : 4 ≤ idx := by
      by_contra hlt4
      exact hne ⟨idx, by omega⟩ rfl
    have h3lt : 3 < idx := by omega
    have hle : L[3]'(by omega) ≤ L[idx]'hidx :=
      List.pairwise_iff_getElem.mp hLsorted 3 idx (by omega) hidx h3lt
    have hne3 : L[3]'(by omega) ≠ L[idx]'hidx := fun h => hne 3 h.symm
    exact lt_of_le_of_ne hle hne3

/-- Abstract pure-pair engine for Half B:
    Given 4 anchors `a : Fin 4 → Fin m` (`A = univ.image a`), 4 top pool items `p : Fin 4 → Fin m`
    forming pairs `pair k = {a k, p (3 - k)}`, and remainder `R = P \ univ.image p`,
    if the budget inequalities for `q = 0, 1, 2, 3` hold, then `Finset.univ \ D` partitions into
    4 single-balanced bundles of value `≥ 1`. -/
lemma algo_B_pure_pair {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6)
    (hR2 : w.val ⟨5, by omega⟩ + w.val ⟨6, by omega⟩ < 1)
    (D : Finset (Fin m)) (r0 : Fin m)
    (hr0_H1 : r0 ∈ H1 m) (hDH1 : D ∩ H1 m = {r0})
    (hDv : bundleVal w.val D < 1)
    (a p : Fin 4 → Fin m)
    (ha_inj : Function.Injective a) (hp_inj : Function.Injective p)
    (hA_eq : Finset.univ.image a = H1 m \ {r0})
    (hp_sub : Finset.univ.image p ⊆ (Finset.univ \ D) \ H1 m)
    (pair : Fin 4 → Finset (Fin m))
    (hpair_def : ∀ k : Fin 4, pair k = {a k, p (Fin.rev k)})
    (R : Finset (Fin m))
    (hR_def : R = ((Finset.univ \ D) \ H1 m) \ Finset.univ.image p)
    (hq0 : ∀ t1 t2 t3 : Fin m,
      (∀ k : Fin 4, bundleVal w.val (pair k) < 1) →
      t1 ∈ R → t2 ∈ R → t3 ∈ R → t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 →
      bundleVal w.val D + w.val t1 + w.val t2 + w.val t3 ≤ 2)
    (hq1 : ∀ (i : Fin 4) (t1 t2 : Fin m),
      1 ≤ bundleVal w.val (pair i) →
      (∀ k, k ≠ i → bundleVal w.val (pair k) < 1) →
      t1 ∈ R → t2 ∈ R → t1 ≠ t2 →
      bundleVal w.val D + bundleVal w.val (pair i) + w.val t1 + w.val t2 ≤ 3)
    (hq2 : ∀ (i j : Fin 4) (t1 : Fin m), i < j →
      1 ≤ bundleVal w.val (pair i) → 1 ≤ bundleVal w.val (pair j) →
      (∀ k, k ≠ i → k ≠ j → bundleVal w.val (pair k) < 1) →
      t1 ∈ R →
      bundleVal w.val D + bundleVal w.val (pair i) + bundleVal w.val (pair j) + w.val t1 ≤ 4)
    (hq3 : ∀ (i j k : Fin 4), i < j → j < k →
      1 ≤ bundleVal w.val (pair i) → 1 ≤ bundleVal w.val (pair j) → 1 ≤ bundleVal w.val (pair k) →
      bundleVal w.val D + bundleVal w.val (pair i) + bundleVal w.val (pair j) + bundleVal w.val (pair k) ≤ 5) :
    ∃ B : Fin 4 → Finset (Fin m),
      (∀ i j : Fin 4, i ≠ j → Disjoint (B i) (B j)) ∧
      Finset.univ.biUnion B = Finset.univ \ D ∧
      (∀ i : Fin 4, (B i ∩ (H1 m \ {r0})).card = 1) ∧
      (∀ i : Fin 4, 1 ≤ bundleVal w.val (B i)) := by
  set A : Finset (Fin m) := H1 m \ {r0}
  set P : Finset (Fin m) := (Finset.univ \ D) \ H1 m
  have hr0_D : r0 ∈ D := (Finset.mem_inter.mp (by rw [hDH1]; simp)).1
  have hAP_disj : Disjoint A P := by
    rw [Finset.disjoint_left]; intro x hxA hxP
    exact (Finset.mem_sdiff.mp hxP).2 (Finset.mem_sdiff.mp hxA).1
  have hAP_union : A ∪ P = Finset.univ \ D := by
    ext x
    simp only [Finset.mem_union, A, P, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro (⟨hxH1, hxr0⟩ | ⟨hxD, _⟩)
      · intro hxD; exact hxr0 (Finset.mem_singleton.mp (by rw [← hDH1]; exact Finset.mem_inter.mpr ⟨hxD, hxH1⟩))
      · exact hxD
    · intro hxD
      by_cases hxH1 : x ∈ H1 m
      · exact Or.inl ⟨hxH1, fun h => hxD (h ▸ hr0_D)⟩
      · exact Or.inr ⟨hxD, hxH1⟩
  have hpair_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (pair i) (pair j) := by
    intro i j hij
    rw [hpair_def i, hpair_def j, Finset.disjoint_left]
    intro x hxi hxj
    have haiA : a i ∈ A := by rw [← hA_eq]; exact Finset.mem_image_of_mem a (Finset.mem_univ i)
    have hajA : a j ∈ A := by rw [← hA_eq]; exact Finset.mem_image_of_mem a (Finset.mem_univ j)
    have hpiP : p (Fin.rev i) ∈ P := hp_sub (Finset.mem_image_of_mem p (Finset.mem_univ _))
    have hpjP : p (Fin.rev j) ∈ P := hp_sub (Finset.mem_image_of_mem p (Finset.mem_univ _))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxi hxj
    rcases hxi with rfl | rfl <;> rcases hxj with h | h
    · exact hij (ha_inj h)
    · exact Finset.disjoint_left.mp hAP_disj haiA (h ▸ hpjP)
    · exact Finset.disjoint_left.mp hAP_disj hajA (h.symm ▸ hpiP)
    · exact hij (Fin.rev_injective (hp_inj h))
  have hpair_R_disj : ∀ k : Fin 4, Disjoint (pair k) R := by
    intro k
    rw [hpair_def k, hR_def, Finset.disjoint_left]
    intro x hxk hxR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxk
    rcases hxk with rfl | rfl
    · have haA : a k ∈ A := by rw [← hA_eq]; exact Finset.mem_image_of_mem a (Finset.mem_univ k)
      exact Finset.disjoint_left.mp hAP_disj haA (Finset.mem_sdiff.mp hxR).1
    · exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_image_of_mem p (Finset.mem_univ _))
  have hpair_union_R : Finset.univ.biUnion pair ∪ R = Finset.univ \ D := by
    rw [← hAP_union]
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, hR_def, Finset.mem_sdiff]
    constructor
    · rintro (⟨k, hxk⟩ | ⟨hxP, _⟩)
      · rw [hpair_def k] at hxk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxk
        rcases hxk with rfl | rfl
        · left; rw [← hA_eq]; exact Finset.mem_image_of_mem a (Finset.mem_univ k)
        · right; exact hp_sub (Finset.mem_image_of_mem p (Finset.mem_univ _))
      · exact Or.inr hxP
    · rintro (hxA | hxP)
      · rw [← hA_eq] at hxA
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
        exact Or.inl ⟨k, by rw [hpair_def k]; simp⟩
      · by_cases hximg : x ∈ Finset.univ.image p
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hximg
          refine Or.inl ⟨Fin.rev j, ?_⟩
          rw [hpair_def (Fin.rev j), Fin.rev_rev]; simp
        · exact Or.inr ⟨hxP, hximg⟩
  have hsum_all : (∑ k : Fin 4, bundleVal w.val (pair k)) + bundleVal w.val R = 6 - bundleVal w.val D := by
    have hdisj_u : Disjoint (Finset.univ.biUnion pair) R :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx1
        exact Finset.disjoint_left.mp (hpair_R_disj k) hxk hx2
    have h1 : bundleVal w.val (Finset.univ \ D) =
        (∑ k : Fin 4, bundleVal w.val (pair k)) + bundleVal w.val R := by
      rw [← hpair_union_R]
      unfold bundleVal
      rw [Finset.sum_union hdisj_u, Finset.sum_biUnion (fun i _ j _ hij => hpair_disj i j hij)]
    have h2 : bundleVal w.val (Finset.univ \ D) + bundleVal w.val D = 6 := by
      have := Finset.sum_sdiff (Finset.subset_univ D) (f := w.val)
      have hu : bundleVal w.val Finset.univ = 6 := by simpa using w.sum_univ
      unfold bundleVal at *; linarith
    linarith
  -- Helper: any bundle `pair k ∪ T` with `T ⊆ R` has `((pair k ∪ T) ∩ A).card = 1`.
  have hcard_one : ∀ (k : Fin 4) (T : Finset (Fin m)), T ⊆ R → ((pair k ∪ T) ∩ A).card = 1 := by
    intro k T hTR
    have heq : (pair k ∪ T) ∩ A = {a k} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, hpair_def k, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨(h | h) | hxT, hxA⟩
        · exact h
        · rw [h] at hxA
          exact absurd (hp_sub (Finset.mem_image_of_mem p (Finset.mem_univ _)))
            (Finset.disjoint_left.mp hAP_disj hxA)
        · exact absurd (Finset.mem_sdiff.mp (hR_def ▸ hTR hxT)).1 (Finset.disjoint_left.mp hAP_disj hxA)
      · rintro h; rw [h]
        exact ⟨Or.inl (Or.inl rfl), by rw [← hA_eq]; exact Finset.mem_image_of_mem a (Finset.mem_univ k)⟩
    rw [heq, Finset.card_singleton]
  -- Partition `Fin 4` into `Q = {k | 1 ≤ v(pair k)}` and `U = {k | v(pair k) < 1}`.
  let Q : Finset (Fin 4) := Finset.univ.filter (fun k => 1 ≤ bundleVal w.val (pair k))
  let U : Finset (Fin 4) := Finset.univ.filter (fun k => ¬ 1 ≤ bundleVal w.val (pair k))
  have hQU_card : Q.card + U.card = 4 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
      (p := fun k => 1 ≤ bundleVal w.val (pair k))
    simpa [Q, U] using this
  -- Dispatch on `Q.card ∈ {0, 1, 2, 3, 4}`.
  have hQle4 : Q.card ≤ 4 := by omega
  -- Helper to assemble 4 bundles from a partition of `R` into `T : Fin 4 → Finset (Fin m)`.
  have assemble : ∀ (T : Fin 4 → Finset (Fin m)),
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) →
      Finset.univ.biUnion T = R →
      (∀ i, 1 ≤ bundleVal w.val (pair i ∪ T i)) →
      ∃ B : Fin 4 → Finset (Fin m),
        (∀ i j : Fin 4, i ≠ j → Disjoint (B i) (B j)) ∧
        Finset.univ.biUnion B = Finset.univ \ D ∧
        (∀ i : Fin 4, (B i ∩ A).card = 1) ∧
        (∀ i : Fin 4, 1 ≤ bundleVal w.val (B i)) := by
    intro T hTdisj hTunion hTval
    have hTsub : ∀ i, T i ⊆ R := fun i => by
      rw [← hTunion]; exact Finset.subset_biUnion_of_mem T (Finset.mem_univ i)
    refine ⟨fun i => pair i ∪ T i, ?_, ?_, fun i => hcard_one i (T i) (hTsub i), hTval⟩
    · intro i j hij
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hpair_disj i j hij, (hpair_R_disj i).mono_right (hTsub j)⟩,
        ⟨(hpair_R_disj j).symm.mono_left (hTsub i), hTdisj i j hij⟩⟩
    · rw [← hpair_union_R, ← hTunion]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨i, hx | hx⟩
        · exact Or.inl ⟨i, hx⟩
        · exact Or.inr ⟨i, hx⟩
      · rintro (⟨i, hx⟩ | ⟨i, hx⟩)
        · exact ⟨i, Or.inl hx⟩
        · exact ⟨i, Or.inr hx⟩
  -- Case split on `Q.card`
  rcases (by omega : Q.card = 4 ∨ Q.card = 3 ∨ Q.card = 2 ∨ Q.card = 1 ∨ Q.card = 0) with
    hQ4 | hQ3 | hQ2 | hQ1 | hQ0
  · -- `q = 4`: give `R` to `0`.
    have hall : ∀ k : Fin 4, 1 ≤ bundleVal w.val (pair k) := by
      have hQuniv : Q = Finset.univ := Finset.eq_univ_of_card Q (by simpa using hQ4)
      intro k
      have hkQ : k ∈ Q := by rw [hQuniv]; exact Finset.mem_univ k
      exact (Finset.mem_filter.mp hkQ).2
    refine assemble (fun k => if k = 0 then R else ∅) ?_ ?_ ?_
    · intro i j hij
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · exact absurd (hi.trans hj.symm) hij
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk⟩; split_ifs at hk <;> [exact hk; exact absurd hk (Finset.notMem_empty _)]
      · intro hx; exact ⟨0, by simp [hx]⟩
    · intro k
      calc 1 ≤ bundleVal w.val (pair k) := hall k
        _ ≤ bundleVal w.val (pair k ∪ (if k = 0 then R else ∅)) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun x _ _ => w.nonneg x)
  · -- `q = 3`: `U = {u}`, give all of `R` to `u`.
    have hU1 : U.card = 1 := by omega
    obtain ⟨u, hUeq⟩ := Finset.card_eq_one.mp hU1
    have hQeq : Q = Finset.univ.erase u := by
      ext k; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hk hku; subst hku
        have : k ∈ U := by rw [hUeq]; simp
        exact (Finset.mem_filter.mp this).2 hk
      · intro hne
        by_contra hlt
        have : k ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        rw [hUeq, Finset.mem_singleton] at this; exact hne this
    -- Sort the 3 elements of `Q`: `i < j < k`
    let LQ := Q.sort (· ≤ ·)
    have hLQlen : LQ.length = 3 := by rw [Finset.length_sort]; exact hQ3
    have hLQnd : LQ.Nodup := Finset.sort_nodup _ _
    have hLQsorted : LQ.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    rcases List.length_eq_three.mp hLQlen with ⟨i, j, k, hLQeq⟩
    rw [hLQeq] at hLQnd hLQsorted
    have hiQ : i ∈ Q := (Finset.mem_sort (· ≤ ·)).mp (by change i ∈ LQ; rw [hLQeq]; simp)
    have hjQ : j ∈ Q := (Finset.mem_sort (· ≤ ·)).mp (by change j ∈ LQ; rw [hLQeq]; simp)
    have hkQ : k ∈ Q := (Finset.mem_sort (· ≤ ·)).mp (by change k ∈ LQ; rw [hLQeq]; simp)
    have hij_ne : i ≠ j := by simp [List.nodup_cons] at hLQnd; exact hLQnd.1.1
    have hik_ne : i ≠ k := by simp [List.nodup_cons] at hLQnd; exact hLQnd.1.2
    have hjk_ne : j ≠ k := by simp [List.nodup_cons] at hLQnd; exact hLQnd.2
    have hij : i < j := lt_of_le_of_ne (by simp [List.pairwise_cons] at hLQsorted; exact hLQsorted.1.1) hij_ne
    have hjk : j < k := lt_of_le_of_ne (by simp [List.pairwise_cons] at hLQsorted; exact hLQsorted.2) hjk_ne
    have hQset : Q = {i, j, k} := by ext x; rw [← Finset.mem_sort (· ≤ ·)]; change x ∈ LQ ↔ _; rw [hLQeq]; simp
    have hsumQ : ∑ x ∈ Q, bundleVal w.val (pair x) =
        bundleVal w.val (pair i) + bundleVal w.val (pair j) + bundleVal w.val (pair k) := by
      rw [hQset, Finset.sum_insert (by simp [hij_ne, hik_ne]), Finset.sum_pair hjk_ne]; ring
    have hsum_split : ∑ x : Fin 4, bundleVal w.val (pair x) =
        bundleVal w.val (pair u) + ∑ x ∈ Q, bundleVal w.val (pair x) := by
      symm; rw [hQeq]; exact Finset.add_sum_erase _ _ (Finset.mem_univ u)
    have hbd := hq3 i j k hij hjk (Finset.mem_filter.mp hiQ).2 (Finset.mem_filter.mp hjQ).2 (Finset.mem_filter.mp hkQ).2
    refine assemble (fun x => if x = u then R else ∅) ?_ ?_ ?_
    · intro x y hxy
      by_cases hx : x = u <;> by_cases hy : y = u
      · exact absurd (hx.trans hy.symm) hxy
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha⟩; split_ifs at ha <;> [exact ha; exact absurd ha (Finset.notMem_empty _)]
      · intro hx; exact ⟨u, by simp [hx]⟩
    · intro x
      by_cases hxu : x = u
      · subst hxu
        simp only [ite_true]
        rw [show bundleVal w.val (pair x ∪ R) = bundleVal w.val (pair x) + bundleVal w.val R from
          Finset.sum_union (hpair_R_disj x)]
        linarith
      · simp only [hxu, ite_false, Finset.union_empty]
        have hxQ : x ∈ Q := by rw [hQeq]; exact Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ _⟩
        exact (Finset.mem_filter.mp hxQ).2
  · -- `q = 2`: `Q = {i, j}` (`i < j`), `U = {u0, u1}`. Fill `u0` minimally from `R`, give rest to `u1`.
    have hU2 : U.card = 2 := by omega
    obtain ⟨i', j', hij', hQeq⟩ := Finset.card_eq_two.mp hQ2
    let i := min i' j'
    let j := max i' j'
    have hij : i < j := lt_of_le_of_ne (min_le_max) (by
      rcases lt_or_gt_of_ne hij' with h | h <;> simp [i, j, min_eq_left, max_eq_right, min_eq_right, max_eq_left, le_of_lt h, ne_of_lt h, ne_of_gt h])
    have hQset : Q = {i, j} := by
      rcases lt_or_gt_of_ne hij' with h | h
      · simp [i, j, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), hQeq]
      · simp [i, j, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), hQeq, Finset.pair_comm]
    obtain ⟨u0, u1, hu01, hUset⟩ := Finset.card_eq_two.mp hU2
    have hiQ : i ∈ Q := by rw [hQset]; simp
    have hjQ : j ∈ Q := by rw [hQset]; simp
    have hu0U : u0 ∈ U := by rw [hUset]; simp
    have hu1U : u1 ∈ U := by rw [hUset]; simp
    have hi_val : 1 ≤ bundleVal w.val (pair i) := (Finset.mem_filter.mp hiQ).2
    have hj_val : 1 ≤ bundleVal w.val (pair j) := (Finset.mem_filter.mp hjQ).2
    have hu0_lt : bundleVal w.val (pair u0) < 1 := not_le.mp (Finset.mem_filter.mp hu0U).2
    have hu1_lt : bundleVal w.val (pair u1) < 1 := not_le.mp (Finset.mem_filter.mp hu1U).2
    have hU_lt : ∀ k, k ≠ i → k ≠ j → bundleVal w.val (pair k) < 1 := by
      intro k hki hkj
      by_contra hge; push_neg at hge
      have hkQ : k ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      rw [hQset] at hkQ; simp [hki, hkj] at hkQ
    have hsum4 : ∑ x : Fin 4, bundleVal w.val (pair x) =
        bundleVal w.val (pair i) + bundleVal w.val (pair j) + bundleVal w.val (pair u0) + bundleVal w.val (pair u1) := by
      have hQU_disj : Disjoint Q U := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      have hQU_univ : Q ∪ U = Finset.univ := by
        ext x; simp only [Q, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact em _
      rw [← hQU_univ, Finset.sum_union hQU_disj, hQset, hUset, Finset.sum_pair (ne_of_lt hij), Finset.sum_pair hu01]; ring
    have hge_u0 : 1 ≤ bundleVal w.val (pair u0 ∪ R) := by
      rw [show bundleVal w.val (pair u0 ∪ R) = bundleVal w.val (pair u0) + bundleVal w.val R from
        Finset.sum_union (hpair_R_disj u0)]
      have hpair_eq : ∀ k : Fin 4, bundleVal w.val (pair k) = w.val (a k) + w.val (p (Fin.rev k)) := by
        intro k
        have hne : a k ≠ p (Fin.rev k) := fun h => by
          have haA : a k ∈ A := by rw [← hA_eq]; exact Finset.mem_image_of_mem a (Finset.mem_univ k)
          have hpP : p (Fin.rev k) ∈ P := hp_sub (Finset.mem_image_of_mem p (Finset.mem_univ _))
          exact Finset.disjoint_left.mp hAP_disj haA (h ▸ hpP)
        unfold bundleVal; rw [hpair_def k, Finset.sum_pair hne]
      have hP_pair_lt1 : ∀ x y : Fin m, x ∈ P → y ∈ P → x ≠ y → w.val x + w.val y < 1 := by
        intro x y hxP hyP hxy
        have hx5 : 5 ≤ x.val := by
          have := (Finset.mem_sdiff.mp hxP).2
          simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this; exact this
        have hy5 : 5 ≤ y.val := by
          have := (Finset.mem_sdiff.mp hyP).2
          simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this; exact this
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
        · have h1 : w.val x ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hx5)
          have h2 : w.val y ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
          linarith
        · have h1 : w.val y ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hy5)
          have h2 : w.val x ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
          linarith
      have hpij_ne : p (Fin.rev i) ≠ p (Fin.rev j) := fun h => ne_of_lt hij (Fin.rev_injective (hp_inj h))
      have hpij_lt1 : w.val (p (Fin.rev i)) + w.val (p (Fin.rev j)) < 1 :=
        hP_pair_lt1 _ _ (hp_sub (Finset.mem_image_of_mem p (Finset.mem_univ _)))
          (hp_sub (Finset.mem_image_of_mem p (Finset.mem_univ _))) hpij_ne
      have hai1 : w.val (a i) ≤ 1 := w.val_le_one (a i)
      have haj1 : w.val (a j) ≤ 1 := w.val_le_one (a j)
      rw [hpair_eq i, hpair_eq j] at hsum4
      linarith
    obtain ⟨T0, t0, hT0R, ht0T0, hT0ge, hT0lt⟩ :=
      exists_minimal_fill w.val (pair u0) R (hpair_R_disj u0) hu0_lt hge_u0
    have hbd := hq2 i j t0 hij hi_val hj_val hU_lt (hT0R ht0T0)
    refine assemble (fun x => if x = u0 then T0 else if x = u1 then R \ T0 else ∅) ?_ ?_ ?_
    · intro x y hxy
      by_cases hx0 : x = u0
      · by_cases hy0 : y = u0
        · exact absurd (hx0.trans hy0.symm) hxy
        · by_cases hy1 : y = u1
          · simp only [hx0, hy0, hy1, hu01.symm, ite_true, ite_false]; exact disjoint_sdiff_self_right
          · simp only [hx0, hy0, hy1, ite_true, ite_false]; exact Finset.disjoint_empty_right _
      · by_cases hx1 : x = u1
        · by_cases hy0 : y = u0
          · simp only [hx0, hx1, hy0, hu01.symm, ite_true, ite_false]; exact disjoint_sdiff_self_left
          · by_cases hy1 : y = u1
            · exact absurd (hx1.trans hy1.symm) hxy
            · simp only [hx0, hx1, hy0, hy1, ite_true, ite_false]; exact Finset.disjoint_empty_right _
        · simp only [hx0, hx1, ite_false]; exact Finset.disjoint_empty_left _
    · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha⟩
        by_cases ha0 : a = u0
        · subst ha0; simp only [ite_true] at ha; exact hT0R ha
        · by_cases ha1 : a = u1
          · subst ha1; simp only [ha0, ite_false, ite_true] at ha; exact (Finset.mem_sdiff.mp ha).1
          · simp only [ha0, ha1, ite_false] at ha; exact absurd ha (Finset.notMem_empty _)
      · intro hxR
        by_cases hxT0 : x ∈ T0
        · exact ⟨u0, by simp [hxT0]⟩
        · exact ⟨u1, by simp [Ne.symm hu01, hxR, hxT0]⟩
    · intro x
      by_cases hx0 : x = u0
      · subst hx0; simpa using hT0ge
      · by_cases hx1 : x = u1
        · subst hx1
          simp only [hx0, ite_false, ite_true]
          have hdisj1 : Disjoint (pair x) (R \ T0) := (hpair_R_disj x).mono_right Finset.sdiff_subset
          have hdisj0 : Disjoint (pair u0) T0 := (hpair_R_disj u0).mono_right hT0R
          have hRsplit : bundleVal w.val (R \ T0) + bundleVal w.val T0 = bundleVal w.val R :=
            Finset.sum_sdiff hT0R
          have h0eq : bundleVal w.val (pair u0 ∪ T0) = bundleVal w.val (pair u0) + bundleVal w.val T0 :=
            Finset.sum_union hdisj0
          rw [show bundleVal w.val (pair x ∪ (R \ T0)) = bundleVal w.val (pair x) + bundleVal w.val (R \ T0) from
            Finset.sum_union hdisj1]
          linarith
        · simp only [hx0, hx1, ite_false, Finset.union_empty]
          have hxQ : x ∈ Q := by
            by_contra hnotQ
            have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hnotQ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
            rw [hUset] at hxU; simp [hx0, hx1] at hxU
          exact (Finset.mem_filter.mp hxQ).2
  · -- `q = 1`: `Q = {i}`, `U = {u0, u1, u2}`. Fill `u0`, then `u1` minimally from `R`, give rest to `u2`.
    have hU3 : U.card = 3 := by omega
    obtain ⟨i, hQset⟩ := Finset.card_eq_one.mp hQ1
    let LU := U.sort (· ≤ ·)
    have hLUlen : LU.length = 3 := by rw [Finset.length_sort]; exact hU3
    have hLUnd : LU.Nodup := Finset.sort_nodup _ _
    rcases List.length_eq_three.mp hLUlen with ⟨u0, u1, u2, hLUeq⟩
    rw [hLUeq] at hLUnd
    have hu01 : u0 ≠ u1 := by simp [List.nodup_cons] at hLUnd; exact hLUnd.1.1
    have hu02 : u0 ≠ u2 := by simp [List.nodup_cons] at hLUnd; exact hLUnd.1.2
    have hu12 : u1 ≠ u2 := by simp [List.nodup_cons] at hLUnd; exact hLUnd.2
    have hUset : U = {u0, u1, u2} := by ext x; rw [← Finset.mem_sort (· ≤ ·)]; change x ∈ LU ↔ _; rw [hLUeq]; simp
    have hiQ : i ∈ Q := by rw [hQset]; simp
    have hu0U : u0 ∈ U := by rw [hUset]; simp
    have hu1U : u1 ∈ U := by rw [hUset]; simp
    have hu2U : u2 ∈ U := by rw [hUset]; simp
    have hi_val : 1 ≤ bundleVal w.val (pair i) := (Finset.mem_filter.mp hiQ).2
    have hu0_lt : bundleVal w.val (pair u0) < 1 := not_le.mp (Finset.mem_filter.mp hu0U).2
    have hu1_lt : bundleVal w.val (pair u1) < 1 := not_le.mp (Finset.mem_filter.mp hu1U).2
    have hu2_lt : bundleVal w.val (pair u2) < 1 := not_le.mp (Finset.mem_filter.mp hu2U).2
    have hU_lt : ∀ k, k ≠ i → bundleVal w.val (pair k) < 1 := by
      intro k hki
      by_contra hge; push_neg at hge
      have hkQ : k ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      rw [hQset, Finset.mem_singleton] at hkQ; exact hki hkQ
    have hsum4 : ∑ x : Fin 4, bundleVal w.val (pair x) =
        bundleVal w.val (pair i) + bundleVal w.val (pair u0) + bundleVal w.val (pair u1) + bundleVal w.val (pair u2) := by
      have hQU_disj : Disjoint Q U := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      have hQU_univ : Q ∪ U = Finset.univ := by
        ext x; simp only [Q, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact em _
      rw [← hQU_univ, Finset.sum_union hQU_disj, hQset, hUset, Finset.sum_singleton,
        Finset.sum_insert (by simp [hu01, hu02]), Finset.sum_pair hu12]; ring
    have hpair_eq : ∀ k : Fin 4, bundleVal w.val (pair k) = w.val (a k) + w.val (p (Fin.rev k)) := by
      intro k
      have hne : a k ≠ p (Fin.rev k) := fun h => by
        have haA : a k ∈ A := by rw [← hA_eq]; exact Finset.mem_image_of_mem a (Finset.mem_univ k)
        have hpP : p (Fin.rev k) ∈ P := hp_sub (Finset.mem_image_of_mem p (Finset.mem_univ _))
        exact Finset.disjoint_left.mp hAP_disj haA (h ▸ hpP)
      unfold bundleVal; rw [hpair_def k, Finset.sum_pair hne]
    have hP_pair_lt1 : ∀ x y : Fin m, x ∈ P → y ∈ P → x ≠ y → w.val x + w.val y < 1 := by
      intro x y hxP hyP hxy
      have hx5 : 5 ≤ x.val := by
        have := (Finset.mem_sdiff.mp hxP).2
        simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this; exact this
      have hy5 : 5 ≤ y.val := by
        have := (Finset.mem_sdiff.mp hyP).2
        simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this; exact this
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
      · have h1 : w.val x ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hx5)
        have h2 : w.val y ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
        linarith
      · have h1 : w.val y ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hy5)
        have h2 : w.val x ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
        linarith
    have hge_u0 : 1 ≤ bundleVal w.val (pair u0 ∪ R) := by
      rw [show bundleVal w.val (pair u0 ∪ R) = bundleVal w.val (pair u0) + bundleVal w.val R from
        Finset.sum_union (hpair_R_disj u0)]
      have hi_le2 : bundleVal w.val (pair i) ≤ 2 := by
        rw [hpair_eq i]; have := w.val_le_one (a i); have := w.val_le_one (p (Fin.rev i)); linarith
      linarith
    obtain ⟨T0, t0, hT0R, ht0T0, hT0ge, hT0lt⟩ :=
      exists_minimal_fill w.val (pair u0) R (hpair_R_disj u0) hu0_lt hge_u0
    have hdisj0 : Disjoint (pair u0) T0 := (hpair_R_disj u0).mono_right hT0R
    have h0eq : bundleVal w.val (pair u0 ∪ T0) = bundleVal w.val (pair u0) + bundleVal w.val T0 :=
      Finset.sum_union hdisj0
    have hRsplit0 : bundleVal w.val (R \ T0) + bundleVal w.val T0 = bundleVal w.val R :=
      Finset.sum_sdiff hT0R
    have hdisj1 : Disjoint (pair u1) (R \ T0) := (hpair_R_disj u1).mono_right Finset.sdiff_subset
    have hge_u1 : 1 ≤ bundleVal w.val (pair u1 ∪ (R \ T0)) := by
      rw [show bundleVal w.val (pair u1 ∪ (R \ T0)) = bundleVal w.val (pair u1) + bundleVal w.val (R \ T0) from
        Finset.sum_union hdisj1]
      have ht0R : t0 ∈ R := hT0R ht0T0
      have ht0P : t0 ∈ P := (Finset.mem_sdiff.mp (hR_def ▸ ht0R)).1
      have hpiP : p (Fin.rev i) ∈ P := hp_sub (Finset.mem_image_of_mem p (Finset.mem_univ _))
      have hne_pt : p (Fin.rev i) ≠ t0 := fun h =>
        (Finset.mem_sdiff.mp (hR_def ▸ ht0R)).2 (h ▸ Finset.mem_image_of_mem p (Finset.mem_univ _))
      have hpt_lt1 : w.val (p (Fin.rev i)) + w.val t0 < 1 := hP_pair_lt1 _ _ hpiP ht0P hne_pt
      have hai1 : w.val (a i) ≤ 1 := w.val_le_one (a i)
      rw [hpair_eq i] at hsum4
      linarith
    obtain ⟨T1, t1, hT1R, ht1T1, hT1ge, hT1lt⟩ :=
      exists_minimal_fill w.val (pair u1) (R \ T0) hdisj1 hu1_lt hge_u1
    have ht01_ne : t0 ≠ t1 := fun h => (Finset.mem_sdiff.mp (hT1R ht1T1)).2 (h ▸ ht0T0)
    have hbd := hq1 i t0 t1 hi_val hU_lt (hT0R ht0T0) (Finset.sdiff_subset (hT1R ht1T1)) ht01_ne
    have hT01_disj : Disjoint T0 T1 := disjoint_sdiff_self_right.mono_right hT1R
    refine assemble (fun x => if x = u0 then T0 else if x = u1 then T1 else if x = u2 then (R \ T0) \ T1 else ∅) ?_ ?_ ?_
    · intro x y hxy
      by_cases hx0 : x = u0
      · by_cases hy0 : y = u0
        · exact absurd (hx0.trans hy0.symm) hxy
        · by_cases hy1 : y = u1
          · simp only [hx0, hy0, hy1, hu01.symm, ite_true, ite_false]; exact hT01_disj
          · by_cases hy2 : y = u2
            · simp only [hx0, hy0, hy1, hy2, hu02.symm, hu12.symm, ite_true, ite_false]; exact disjoint_sdiff_self_right.mono_right Finset.sdiff_subset
            · simp only [hx0, hy0, hy1, hy2, ite_true, ite_false]; exact Finset.disjoint_empty_right _
      · by_cases hx1 : x = u1
        · by_cases hy0 : y = u0
          · simp only [hx0, hx1, hy0, hu01.symm, ite_true, ite_false]; exact hT01_disj.symm
          · by_cases hy1 : y = u1
            · exact absurd (hx1.trans hy1.symm) hxy
            · by_cases hy2 : y = u2
              · simp only [hx0, hx1, hy0, hy1, hy2, hu01.symm, hu02.symm, hu12.symm, ite_true, ite_false]; exact disjoint_sdiff_self_right
              · simp only [hx0, hx1, hy0, hy1, hy2, ite_true, ite_false]; exact Finset.disjoint_empty_right _
        · by_cases hx2 : x = u2
          · by_cases hy0 : y = u0
            · simp only [hx0, hx1, hx2, hy0, hu02.symm, hu12.symm, ite_true, ite_false]; exact disjoint_sdiff_self_left.mono_left Finset.sdiff_subset
            · by_cases hy1 : y = u1
              · simp only [hx0, hx1, hx2, hy0, hy1, hu01.symm, hu02.symm, hu12.symm, ite_true, ite_false]; exact disjoint_sdiff_self_left
              · by_cases hy2 : y = u2
                · exact absurd (hx2.trans hy2.symm) hxy
                · simp only [hx0, hx1, hx2, hy0, hy1, hy2, ite_true, ite_false]; exact Finset.disjoint_empty_right _
          · simp only [hx0, hx1, hx2, ite_false]; exact Finset.disjoint_empty_left _
    · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha⟩
        by_cases ha0 : a = u0
        · subst ha0; simp only [ite_true] at ha; exact hT0R ha
        · by_cases ha1 : a = u1
          · subst ha1; simp only [ha0, ite_false, ite_true] at ha; exact Finset.sdiff_subset (hT1R ha)
          · by_cases ha2 : a = u2
            · subst ha2; simp only [ha0, ha1, ite_false, ite_true] at ha
              exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1
            · simp only [ha0, ha1, ha2, ite_false] at ha; exact absurd ha (Finset.notMem_empty _)
      · intro hxR
        by_cases hxT0 : x ∈ T0
        · exact ⟨u0, by simp [hxT0]⟩
        · by_cases hxT1 : x ∈ T1
          · exact ⟨u1, by simp [Ne.symm hu01, hxT1]⟩
          · exact ⟨u2, by simp [Ne.symm hu02, Ne.symm hu12, hxR, hxT0, hxT1]⟩
    · intro x
      by_cases hx0 : x = u0
      · subst hx0; simpa using hT0ge
      · by_cases hx1 : x = u1
        · subst hx1; simp only [hx0, ite_false, ite_true]; exact hT1ge
        · by_cases hx2 : x = u2
          · subst hx2
            simp only [hx0, hx1, ite_false, ite_true]
            have hdisj2 : Disjoint (pair x) ((R \ T0) \ T1) :=
              (hpair_R_disj x).mono_right (Finset.sdiff_subset.trans Finset.sdiff_subset)
            have hdisj1' : Disjoint (pair u1) T1 := (hpair_R_disj u1).mono_right (hT1R.trans Finset.sdiff_subset)
            have h1eq : bundleVal w.val (pair u1 ∪ T1) = bundleVal w.val (pair u1) + bundleVal w.val T1 :=
              Finset.sum_union hdisj1'
            have hRsplit1 : bundleVal w.val ((R \ T0) \ T1) + bundleVal w.val T1 = bundleVal w.val (R \ T0) :=
              Finset.sum_sdiff hT1R
            rw [show bundleVal w.val (pair x ∪ ((R \ T0) \ T1)) =
              bundleVal w.val (pair x) + bundleVal w.val ((R \ T0) \ T1) from Finset.sum_union hdisj2]
            linarith
          · simp only [hx0, hx1, hx2, ite_false, Finset.union_empty]
            have hxQ : x ∈ Q := by
              by_contra hnotQ
              have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hnotQ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
              rw [hUset] at hxU; simp [hx0, hx1, hx2] at hxU
            exact (Finset.mem_filter.mp hxQ).2
  · -- `q = 0`: fill `0, 1, 2` minimally from `R`, give rest to `3`.
    have hall_lt : ∀ k : Fin 4, bundleVal w.val (pair k) < 1 := by
      intro k
      by_contra hge; push_neg at hge
      have hkQ : k ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      rw [Finset.card_eq_zero.mp hQ0] at hkQ; exact Finset.notMem_empty _ hkQ
    have hsum4 : ∑ x : Fin 4, bundleVal w.val (pair x) =
        bundleVal w.val (pair 0) + bundleVal w.val (pair 1) + bundleVal w.val (pair 2) + bundleVal w.val (pair 3) := by
      have h4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
      rw [h4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]; ring
    have hP_pair_lt1 : ∀ x y : Fin m, x ∈ P → y ∈ P → x ≠ y → w.val x + w.val y < 1 := by
      intro x y hxP hyP hxy
      have hx5 : 5 ≤ x.val := by
        have := (Finset.mem_sdiff.mp hxP).2
        simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this; exact this
      have hy5 : 5 ≤ y.val := by
        have := (Finset.mem_sdiff.mp hyP).2
        simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this; exact this
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
      · have h1 : w.val x ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hx5)
        have h2 : w.val y ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
        linarith
      · have h1 : w.val y ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hy5)
        have h2 : w.val x ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
        linarith
    have h0lt := hall_lt 0; have h1lt := hall_lt 1; have h2lt := hall_lt 2; have h3lt := hall_lt 3
    have hge0 : 1 ≤ bundleVal w.val (pair 0 ∪ R) := by
      rw [show bundleVal w.val (pair 0 ∪ R) = bundleVal w.val (pair 0) + bundleVal w.val R from
        Finset.sum_union (hpair_R_disj 0)]
      linarith
    obtain ⟨T0, t0, hT0R, ht0T0, hT0ge, hT0lt⟩ :=
      exists_minimal_fill w.val (pair 0) R (hpair_R_disj 0) h0lt hge0
    have h0eq : bundleVal w.val (pair 0 ∪ T0) = bundleVal w.val (pair 0) + bundleVal w.val T0 :=
      Finset.sum_union ((hpair_R_disj 0).mono_right hT0R)
    have hRsplit0 : bundleVal w.val (R \ T0) + bundleVal w.val T0 = bundleVal w.val R :=
      Finset.sum_sdiff hT0R
    have hdisj1 : Disjoint (pair 1) (R \ T0) := (hpair_R_disj 1).mono_right Finset.sdiff_subset
    have hge1 : 1 ≤ bundleVal w.val (pair 1 ∪ (R \ T0)) := by
      rw [show bundleVal w.val (pair 1 ∪ (R \ T0)) = bundleVal w.val (pair 1) + bundleVal w.val (R \ T0) from
        Finset.sum_union hdisj1]
      have ht01 : w.val t0 ≤ 1 := w.val_le_one t0
      linarith
    obtain ⟨T1, t1, hT1R, ht1T1, hT1ge, hT1lt⟩ :=
      exists_minimal_fill w.val (pair 1) (R \ T0) hdisj1 h1lt hge1
    have h1eq : bundleVal w.val (pair 1 ∪ T1) = bundleVal w.val (pair 1) + bundleVal w.val T1 :=
      Finset.sum_union ((hpair_R_disj 1).mono_right (hT1R.trans Finset.sdiff_subset))
    have hRsplit1 : bundleVal w.val ((R \ T0) \ T1) + bundleVal w.val T1 = bundleVal w.val (R \ T0) :=
      Finset.sum_sdiff hT1R
    have ht01_ne : t0 ≠ t1 := fun h => (Finset.mem_sdiff.mp (hT1R ht1T1)).2 (h ▸ ht0T0)
    have hdisj2 : Disjoint (pair 2) ((R \ T0) \ T1) :=
      (hpair_R_disj 2).mono_right (Finset.sdiff_subset.trans Finset.sdiff_subset)
    have hge2 : 1 ≤ bundleVal w.val (pair 2 ∪ ((R \ T0) \ T1)) := by
      rw [show bundleVal w.val (pair 2 ∪ ((R \ T0) \ T1)) =
        bundleVal w.val (pair 2) + bundleVal w.val ((R \ T0) \ T1) from Finset.sum_union hdisj2]
      have ht0P : t0 ∈ P := (Finset.mem_sdiff.mp (hR_def ▸ hT0R ht0T0)).1
      have ht1P : t1 ∈ P := (Finset.mem_sdiff.mp (hR_def ▸ Finset.sdiff_subset (hT1R ht1T1))).1
      have ht01_lt1 : w.val t0 + w.val t1 < 1 := hP_pair_lt1 t0 t1 ht0P ht1P ht01_ne
      linarith
    obtain ⟨T2, t2, hT2R, ht2T2, hT2ge, hT2lt⟩ :=
      exists_minimal_fill w.val (pair 2) ((R \ T0) \ T1) hdisj2 h2lt hge2
    have h2eq : bundleVal w.val (pair 2 ∪ T2) = bundleVal w.val (pair 2) + bundleVal w.val T2 :=
      Finset.sum_union ((hpair_R_disj 2).mono_right (hT2R.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)))
    have hRsplit2 : bundleVal w.val (((R \ T0) \ T1) \ T2) + bundleVal w.val T2 = bundleVal w.val ((R \ T0) \ T1) :=
      Finset.sum_sdiff hT2R
    have ht02_ne : t0 ≠ t2 := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hT2R ht2T2)).1).2 (h ▸ ht0T0)
    have ht12_ne : t1 ≠ t2 := fun h => (Finset.mem_sdiff.mp (hT2R ht2T2)).2 (h ▸ ht1T1)
    have hbd := hq0 t0 t1 t2 hall_lt (hT0R ht0T0) (Finset.sdiff_subset (hT1R ht1T1))
      (Finset.sdiff_subset (Finset.sdiff_subset (hT2R ht2T2))) ht01_ne ht02_ne ht12_ne
    have hT01_disj : Disjoint T0 T1 := disjoint_sdiff_self_right.mono_right hT1R
    have hT02_disj : Disjoint T0 T2 :=
      (disjoint_sdiff_self_right.mono_right Finset.sdiff_subset).mono_right hT2R
    have hT12_disj : Disjoint T1 T2 := disjoint_sdiff_self_right.mono_right hT2R
    let T3 : Finset (Fin m) := ((R \ T0) \ T1) \ T2
    let Tf : Fin 4 → Finset (Fin m) := ![T0, T1, T2, T3]
    refine assemble Tf ?_ ?_ ?_
    · intro x y hxy
      fin_cases x <;> fin_cases y
      · exact absurd rfl hxy
      · exact hT01_disj
      · exact hT02_disj
      · exact disjoint_sdiff_self_right.mono_right (Finset.sdiff_subset.trans Finset.sdiff_subset)
      · exact hT01_disj.symm
      · exact absurd rfl hxy
      · exact hT12_disj
      · exact disjoint_sdiff_self_right.mono_right Finset.sdiff_subset
      · exact hT02_disj.symm
      · exact hT12_disj.symm
      · exact absurd rfl hxy
      · exact disjoint_sdiff_self_right
      · exact disjoint_sdiff_self_left.mono_left (Finset.sdiff_subset.trans Finset.sdiff_subset)
      · exact disjoint_sdiff_self_left.mono_left Finset.sdiff_subset
      · exact disjoint_sdiff_self_left
      · exact absurd rfl hxy
    · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha⟩
        fin_cases a
        · exact hT0R ha
        · exact Finset.sdiff_subset (hT1R ha)
        · exact Finset.sdiff_subset (Finset.sdiff_subset (hT2R ha))
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1).1
      · intro hxR
        by_cases hx0 : x ∈ T0
        · exact ⟨0, hx0⟩
        · by_cases hx1 : x ∈ T1
          · exact ⟨1, hx1⟩
          · by_cases hx2 : x ∈ T2
            · exact ⟨2, hx2⟩
            · exact ⟨3, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxR, hx0⟩, hx1⟩, hx2⟩⟩
    · intro x
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by fin_cases x <;> simp) with rfl | rfl | rfl | rfl
      · exact hT0ge
      · exact hT1ge
      · exact hT2ge
      · change 1 ≤ bundleVal w.val (pair 3 ∪ T3)
        have hdisj3 : Disjoint (pair 3) T3 :=
          (hpair_R_disj 3).mono_right (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
        rw [show bundleVal w.val (pair 3 ∪ T3) = bundleVal w.val (pair 3) + bundleVal w.val T3 from
          Finset.sum_union hdisj3]
        linarith

/-! ## Sorted Anchors `H1 \ {r0}` -/

def sortedAnchor {m : ℕ} (hm : 12 ≤ m) (r0 : Fin m) (k : Fin 4) : Fin m :=
  ⟨if k.val < r0.val then k.val else k.val + 1, by split_ifs <;> omega⟩

lemma sortedAnchor_strictMono {m : ℕ} (hm : 12 ≤ m) (r0 : Fin m) :
    StrictMono (sortedAnchor hm r0) := by
  intro i j hij
  show (sortedAnchor hm r0 i).val < (sortedAnchor hm r0 j).val
  dsimp [sortedAnchor]
  split_ifs <;> omega

lemma sortedAnchor_image {m : ℕ} (hm : 12 ≤ m) (r0 : Fin m) (hr0 : r0.val < 5) :
    Finset.univ.image (sortedAnchor hm r0) = H1 m \ {r0} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, H1,
    Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨?_, ?_⟩
    · dsimp [sortedAnchor]; split_ifs <;> omega
    · intro h
      have hv := congrArg Fin.val h
      dsimp [sortedAnchor] at hv
      split_ifs at hv <;> omega
  · rintro ⟨hx5, hxr0⟩
    have hvne : x.val ≠ r0.val := fun h => hxr0 (Fin.ext h)
    by_cases hlt : x.val < r0.val
    · refine ⟨⟨x.val, by omega⟩, Fin.ext ?_⟩
      dsimp [sortedAnchor]; simp [hlt]
    · refine ⟨⟨x.val - 1, by omega⟩, Fin.ext ?_⟩
      dsimp [sortedAnchor]
      have hnot : ¬ x.val - 1 < r0.val := by omega
      simp [hnot]; omega

/-! ## Helper: Sorting 2 or 3 Distinct Elements of `Fin m` -/

lemma sort_two {m : ℕ} {x y : Fin m} (hxy : x ≠ y) :
    ∃ u1 u2 : Fin m, u1 < u2 ∧ ({u1, u2} : Finset (Fin m)) = {x, y} := by
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h, rfl⟩
  · exact ⟨y, x, h, Finset.pair_comm _ _⟩

lemma sort_three {m : ℕ} {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ u1 u2 u3 : Fin m, u1 < u2 ∧ u2 < u3 ∧
      ({u1, u2, u3} : Finset (Fin m)) = {x, y, z} := by
  let S : Finset (Fin m) := {x, y, z}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  let L := S.sort (· ≤ ·)
  have hLlen : L.length = 3 := by rw [Finset.length_sort]; exact hScard
  have hLnd : L.Nodup := Finset.sort_nodup _ _
  have hLsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  rcases List.length_eq_three.mp hLlen with ⟨u1, u2, u3, hLeq⟩
  rw [hLeq] at hLnd hLsorted
  have h12ne : u1 ≠ u2 := by simp [List.nodup_cons] at hLnd; exact hLnd.1.1
  have h23ne : u2 ≠ u3 := by simp [List.nodup_cons] at hLnd; exact hLnd.2
  have h12lt : u1 < u2 := lt_of_le_of_ne (by simp [List.pairwise_cons] at hLsorted; exact hLsorted.1.1) h12ne
  have h23lt : u2 < u3 := lt_of_le_of_ne (by simp [List.pairwise_cons] at hLsorted; exact hLsorted.2) h23ne
  refine ⟨u1, u2, u3, h12lt, h23lt, ?_⟩
  symm; ext w; change w ∈ S ↔ _; rw [← Finset.mem_sort (· ≤ ·)]; change w ∈ L ↔ _; rw [hLeq]; simp

/-! ## Half B Theorem 1: Property `Q+` -/

theorem halfB_propQ {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6)
    (hR1 : w.val ⟨0, by omega⟩ < 1)
    (hR2 : w.val ⟨5, by omega⟩ + w.val ⟨6, by omega⟩ < 1)
    (D : Finset (Fin m)) (r0 : Fin m) (hr0 : r0.val < 5)
    (hDH1 : D ∩ H1 m = {r0})
    (hDv : bundleVal w.val D < 1)
    (hQ : HasPropQ r0 D) :
    ∃ B : Fin 4 → Finset (Fin m),
      (∀ i j : Fin 4, i ≠ j → Disjoint (B i) (B j)) ∧
      Finset.univ.biUnion B = Finset.univ \ D ∧
      (∀ i : Fin 4, (B i ∩ (H1 m \ {r0})).card = 1) ∧
      (∀ i : Fin 4, 1 ≤ bundleVal w.val (B i)) := by
  obtain ⟨g, hgD, hg5, hg_le⟩ := hQ
  set P : Finset (Fin m) := (Finset.univ \ D) \ H1 m
  have hcond : r0.val < 4 ∨ (⟨5, by omega⟩ : Fin m) ∈ D := by
    by_cases hlt4 : r0.val < 4
    · exact Or.inl hlt4
    · right
      have hg_eq : g = ⟨5, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hg_eq ▸ hgD
  have hP4 : 4 ≤ P.card := card_pool_ge_four hm w hR1 hR2 D r0 hr0 hDH1 hDv hcond
  obtain ⟨p, hpP, hp_mono, hp_top⟩ := exists_four_sorted_subset P hP4
  let a : Fin 4 → Fin m := sortedAnchor hm r0
  have ha_mono : StrictMono a := sortedAnchor_strictMono hm r0
  have hA_eq : Finset.univ.image a = H1 m \ {r0} := sortedAnchor_image hm r0 hr0
  have hr0_H1 : r0 ∈ H1 m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩
  have hp_ge5 : ∀ k : Fin 4, 5 + k.val ≤ (p k).val := by
    intro k
    induction hk : k.val generalizing k with
    | zero =>
      have hk0 : k = 0 := Fin.ext hk
      subst hk0
      have hnotH1 := (Finset.mem_sdiff.mp (hpP 0)).2
      simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotH1
      omega
    | succ n ih =>
      have hn : n < 4 := by omega
      have hlt : p ⟨n, hn⟩ < p k := hp_mono (Fin.mk_lt_mk.mpr (by omega))
      have hprev := ih ⟨n, hn⟩ rfl
      have : (p ⟨n, hn⟩).val < (p k).val := hlt
      omega
  have hg_not_P : g ∉ P := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 hgD
  -- Key index bound: `9 - (a k).val ≤ (p (Fin.rev k)).val` for all `k : Fin 4`.
  have hidx : ∀ k : Fin 4, 9 - (a k).val ≤ (p (Fin.rev k)).val := by
    intro k
    have hbase : 8 - k.val ≤ (p (Fin.rev k)).val := by
      have := hp_ge5 (Fin.rev k)
      have hrev : (Fin.rev k).val = 3 - k.val := by rw [Fin.val_rev]; omega
      omega
    by_cases hkr0 : k.val < r0.val
    · have hak : (a k).val = k.val := by dsimp [a, sortedAnchor]; simp [hkr0]
      rw [hak]
      by_contra hlt
      push_neg at hlt
      -- Then `{g, p 0, ..., p (Fin.rev k)}` all lie in `Finset.Icc 5 (8 - k.val)`.
      let S : Finset (Fin m) := insert g ((Finset.univ.filter (fun j : Fin 4 => j ≤ Fin.rev k)).image p)
      have hSsub : S.image Fin.val ⊆ Finset.Icc 5 (8 - k.val) := by
        intro n hn
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hn
        simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
        rw [Finset.mem_Icc]
        rcases hxS with rfl | ⟨j, hjle, rfl⟩
        · omega
        · have hj5 := hp_ge5 j
          have hjp : (p j).val ≤ (p (Fin.rev k)).val := hp_mono.monotone hjle
          omega
      have hScard_le : (S.image Fin.val).card ≤ (Finset.Icc 5 (8 - k.val)).card :=
        Finset.card_le_card hSsub
      have hS_inj : (S.image Fin.val).card = S.card :=
        Finset.card_image_of_injective S Fin.val_injective
      have hg_not_img : g ∉ (Finset.univ.filter (fun j : Fin 4 => j ≤ Fin.rev k)).image p := by
        intro hmem; obtain ⟨j, _, hjg⟩ := Finset.mem_image.mp hmem
        exact hg_not_P (hjg ▸ hpP j)
      have hScard : S.card = (3 - k.val) + 2 := by
        rw [Finset.card_insert_of_notMem hg_not_img, Finset.card_image_of_injective _ hp_mono.injective]
        have hfilt : (Finset.univ.filter (fun j : Fin 4 => j ≤ Fin.rev k)).card = (Fin.rev k).val + 1 := by
          have hbij : Finset.univ.filter (fun j : Fin 4 => j ≤ Fin.rev k) =
              (Finset.range ((Fin.rev k).val + 1)).attach.image (fun x => ⟨x.1, by
                have := Finset.mem_range.mp x.2; omega⟩) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hj; exact ⟨j.val, Nat.lt_succ_of_le hj, Fin.ext rfl⟩
            · rintro ⟨x, hx, rfl⟩; exact Nat.lt_succ_iff.mp hx
          rw [hbij, Finset.card_image_of_injective]
          · simp
          · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
        rw [hfilt, Fin.val_rev]; omega
      rw [hS_inj, hScard, Nat.card_Icc] at hScard_le
      omega
    · have hak : (a k).val = k.val + 1 := by dsimp [a, sortedAnchor]; simp [hkr0]
      omega
  -- Every `t ∈ R` has `p 3 < t` and `10 ≤ t.val`.
  set R : Finset (Fin m) := P \ Finset.univ.image p
  have ht_gt_p3 : ∀ t ∈ R, p 3 < t := by
    intro t htR
    have htP : t ∈ P := (Finset.mem_sdiff.mp htR).1
    have ht_not : ∀ i : Fin 4, t ≠ p i := fun i hi =>
      (Finset.mem_sdiff.mp htR).2 (hi ▸ Finset.mem_image_of_mem p (Finset.mem_univ i))
    exact hp_top t htP ht_not
  have ht_ge10 : ∀ t ∈ R, 10 ≤ t.val := by
    intro t htR
    by_contra hlt10
    push_neg at hlt10
    have htp3 := ht_gt_p3 t htR
    let S : Finset (Fin m) := insert g (insert t (Finset.univ.image p))
    have hSsub : S.image Fin.val ⊆ Finset.Icc 5 9 := by
      intro n hn
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hn
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hxS
      rw [Finset.mem_Icc]
      rcases hxS with h | h | ⟨j, h⟩
      · rw [h]; omega
      · rw [h]; have hp3_5 := hp_ge5 3; have : (p 3).val < t.val := htp3; omega
      · rw [← h]; have hj5 := hp_ge5 j; have hj3 : (p j).val ≤ (p 3).val := hp_mono.monotone (Fin.le_last j)
        have : (p 3).val < t.val := htp3; omega
    have hle := Finset.card_le_card hSsub
    rw [Finset.card_image_of_injective S Fin.val_injective] at hle
    have ht_not_img : t ∉ Finset.univ.image p := (Finset.mem_sdiff.mp htR).2
    have hg_not_t : g ≠ t := fun h => hg_not_P (h ▸ (Finset.mem_sdiff.mp htR).1)
    have hg_not_img : g ∉ Finset.univ.image p := fun h => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h; exact hg_not_P (hpP j)
    have hScard : S.card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [hg_not_t, hg_not_img]),
        Finset.card_insert_of_notMem ht_not_img, Finset.card_image_of_injective _ hp_mono.injective]
      simp
    rw [hScard, Nat.card_Icc] at hle
    omega
  let pair : Fin 4 → Finset (Fin m) := fun k => {a k, p (Fin.rev k)}
  have hpair_val : ∀ k : Fin 4, bundleVal w.val (pair k) = w.val (a k) + w.val (p (Fin.rev k)) := by
    intro k
    have hne : a k ≠ p (Fin.rev k) := fun h => by
      have ha5 : (a k).val < 5 := by dsimp [a, sortedAnchor]; split_ifs <;> omega
      have hp5 := hp_ge5 (Fin.rev k)
      have := congrArg Fin.val h; omega
    unfold bundleVal; rw [Finset.sum_pair hne]
  have hp_sub : Finset.univ.image p ⊆ P := by
    intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hpP j
  refine algo_B_pure_pair hm w hR2 D r0 hr0_H1 hDH1 hDv a p ha_mono.injective hp_mono.injective
    hA_eq hp_sub pair (fun _ => rfl) R rfl ?_ ?_ ?_ ?_
  · -- `hq0`: 3 distinct items in `R` are `≥ 10, 11, 12`, sum `≤ 1` by `pigeonhole_three`.
    intro t1 t2 t3 _ ht1 ht2 ht3 h12 h13 h23
    obtain ⟨u1, u2, u3, hu12, hu23, hset⟩ := sort_three h12 h13 h23
    have hu1R : u1 ∈ R := by
      have : u1 ∈ ({t1, t2, t3} : Finset (Fin m)) := by rw [← hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> assumption
    have hu1_10 : 10 ≤ u1.val := ht_ge10 u1 hu1R
    have hm13 : 13 ≤ m := by
      have : u1.val < u2.val := hu12; have : u2.val < u3.val := hu23; have := u3.isLt; omega
    have hsum_eq : w.val t1 + w.val t2 + w.val t3 = w.val u1 + w.val u2 + w.val u3 := by
      have h1 : ∑ x ∈ ({t1, t2, t3} : Finset (Fin m)), w.val x = w.val t1 + w.val t2 + w.val t3 := by
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
      have h2 : ∑ x ∈ ({u1, u2, u3} : Finset (Fin m)), w.val x = w.val u1 + w.val u2 + w.val u3 := by
        rw [Finset.sum_insert (by simp [ne_of_lt hu12, ne_of_lt (lt_trans hu12 hu23)]),
          Finset.sum_pair (ne_of_lt hu23)]; ring
      rw [← h1, ← hset, h2]
    have hpig := w.pigeonhole_three (by omega) (by omega : 2 * 6 < m)
    have hv1 : w.val u1 ≤ w.val ⟨10, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
    have hv2 : w.val u2 ≤ w.val ⟨11, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by have : u1.val < u2.val := hu12; omega))
    have hv3 : w.val u3 ≤ w.val ⟨12, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by have : u1.val < u2.val := hu12; have : u2.val < u3.val := hu23; omega))
    have h3le1 : w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ ≤ 1 := by
      have h10 : w.val ⟨10, by omega⟩ ≤ w.val ⟨10, by omega⟩ := le_rfl
      simpa using hpig
    linarith
  · -- `hq1`: `pigeonhole_b_three` with `b = a i`, `y1 = p (Fin.rev i)`, `y2 = u1`, `y3 = u2`.
    intro i t1 t2 _ _ ht1 ht2 h12
    obtain ⟨u1, u2, hu12, hset⟩ := sort_two h12
    have hu1R : u1 ∈ R := by
      have : u1 ∈ ({t1, t2} : Finset (Fin m)) := by rw [← hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    have hsum_eq : w.val t1 + w.val t2 = w.val u1 + w.val u2 := by
      have h1 : ∑ x ∈ ({t1, t2} : Finset (Fin m)), w.val x = w.val t1 + w.val t2 := Finset.sum_pair h12
      have h2 : ∑ x ∈ ({u1, u2} : Finset (Fin m)), w.val x = w.val u1 + w.val u2 := Finset.sum_pair (ne_of_lt hu12)
      rw [← h1, ← hset, h2]
    have hpy1 : p (Fin.rev i) < u1 := lt_of_le_of_lt (hp_mono.monotone (Fin.le_last _)) (ht_gt_p3 u1 hu1R)
    have hpig := pigeonhole_b_three hm w hR1 hR2 (b := a i) (y1 := p (Fin.rev i)) (y2 := u1) (y3 := u2)
      (by dsimp [a, sortedAnchor]; split_ifs <;> omega) (hidx i) hpy1 hu12
    rw [hpair_val i]; linarith
  · -- `hq2`: `pigeonhole_b_three` with `b = a j`, `y1 = p (Fin.rev j)`, `y2 = p (Fin.rev i)`, `y3 = t1`.
    intro i j t1 hij _ _ _ ht1
    have hrev : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
    have hpji : p (Fin.rev j) < p (Fin.rev i) := hp_mono hrev
    have hpit : p (Fin.rev i) < t1 := lt_of_le_of_lt (hp_mono.monotone (Fin.le_last _)) (ht_gt_p3 t1 ht1)
    have hpig := pigeonhole_b_three hm w hR1 hR2 (b := a j) (y1 := p (Fin.rev j)) (y2 := p (Fin.rev i)) (y3 := t1)
      (by dsimp [a, sortedAnchor]; split_ifs <;> omega) (hidx j) hpji hpit
    have hai1 : w.val (a i) < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
    rw [hpair_val i, hpair_val j]; linarith
  · -- `hq3`: `pigeonhole_b_three` with `b = a k`, `y1 = p (Fin.rev k)`, `y2 = p (Fin.rev j)`, `y3 = p (Fin.rev i)`.
    intro i j k hij hjk _ _ _
    have hpkj : p (Fin.rev k) < p (Fin.rev j) := hp_mono (Fin.rev_lt_rev.mpr hjk)
    have hpji : p (Fin.rev j) < p (Fin.rev i) := hp_mono (Fin.rev_lt_rev.mpr hij)
    have hpig := pigeonhole_b_three hm w hR1 hR2 (b := a k) (y1 := p (Fin.rev k)) (y2 := p (Fin.rev j)) (y3 := p (Fin.rev i))
      (by dsimp [a, sortedAnchor]; split_ifs <;> omega) (hidx k) hpkj hpji
    have hai1 : w.val (a i) < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
    have haj1 : w.val (a j) < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
    rw [hpair_val i, hpair_val j, hpair_val k]; linarith

/-! ## Half B Theorem 2: `r0 = 0` under `¬(S1 ∧ S2)` -/

theorem halfB_not_S1S2_r0 {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6)
    (hR1 : w.val ⟨0, by omega⟩ < 1)
    (hR2 : w.val ⟨5, by omega⟩ + w.val ⟨6, by omega⟩ < 1)
    (hnotS1S2 : ¬ (IsS1 hm w ∧ IsS2 hm w))
    (D : Finset (Fin m)) (r0 : Fin m) (hr0_eq : r0.val = 0)
    (hDH1 : D ∩ H1 m = {r0})
    (hDv : bundleVal w.val D < 1) :
    ∃ B : Fin 4 → Finset (Fin m),
      (∀ i j : Fin 4, i ≠ j → Disjoint (B i) (B j)) ∧
      Finset.univ.biUnion B = Finset.univ \ D ∧
      (∀ i : Fin 4, (B i ∩ (H1 m \ {r0})).card = 1) ∧
      (∀ i : Fin 4, 1 ≤ bundleVal w.val (B i)) := by
  by_cases hQ : HasPropQ r0 D
  · exact halfB_propQ hm w hR1 hR2 D r0 (by omega) hDH1 hDv hQ
  · -- `¬HasPropQ r0 D` with `r0 = 0` means `D ∩ {5, 6, 7, 8, 9} = ∅`.
    have hnotD : ∀ (n : ℕ) (h5 : 5 ≤ n) (h9 : n ≤ 9), (⟨n, by omega⟩ : Fin m) ∉ D := by
      intro n h5 h9 hnD
      exact hQ ⟨⟨n, by omega⟩, hnD, by dsimp; omega, by dsimp; omega⟩
    set P : Finset (Fin m) := (Finset.univ \ D) \ H1 m
    let a : Fin 4 → Fin m := sortedAnchor hm r0
    have ha_val : ∀ k : Fin 4, (a k).val = k.val + 1 := by
      intro k; dsimp [a, sortedAnchor]; simp [hr0_eq]
    have ha_mono : StrictMono a := sortedAnchor_strictMono hm r0
    have hA_eq : Finset.univ.image a = H1 m \ {r0} := sortedAnchor_image hm r0 (by omega)
    let p : Fin 4 → Fin m := fun k => ⟨5 + k.val, by omega⟩
    have hp_mono : StrictMono p := fun i j hij => Fin.mk_lt_mk.mpr (by have : i.val < j.val := hij; omega)
    have hp_sub : Finset.univ.image p ⊆ P := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotD (5 + k.val) (by omega) (by omega)⟩, ?_⟩
      simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, p]; omega
    set R : Finset (Fin m) := P \ Finset.univ.image p
    have ht_ge9 : ∀ t ∈ R, 9 ≤ t.val := by
      intro t htR
      have htP : t ∈ P := (Finset.mem_sdiff.mp htR).1
      have ht5 : 5 ≤ t.val := by
        have := (Finset.mem_sdiff.mp htP).2
        simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this; exact this
      by_contra hlt9
      have hmem : t ∈ Finset.univ.image p := by
        rw [Finset.mem_image]
        refine ⟨⟨t.val - 5, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [p]; omega)⟩
      exact (Finset.mem_sdiff.mp htR).2 hmem
    have hidx : ∀ k : Fin 4, 9 - (a k).val ≤ (p (Fin.rev k)).val := by
      intro k; rw [ha_val k]; dsimp [p]; have hrev := Fin.val_rev k; omega
    let pair : Fin 4 → Finset (Fin m) := fun k => {a k, p (Fin.rev k)}
    have hpair_val : ∀ k : Fin 4, bundleVal w.val (pair k) = w.val (a k) + w.val (p (Fin.rev k)) := by
      intro k
      have hne : a k ≠ p (Fin.rev k) := fun h => by
        have := congrArg Fin.val h; rw [ha_val k] at this; dsimp [p] at this; omega
      unfold bundleVal; rw [Finset.sum_pair hne]
    have hr0_H1 : r0 ∈ H1 m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    refine algo_B_pure_pair hm w hR2 D r0 hr0_H1 hDH1 hDv a p ha_mono.injective hp_mono.injective
      hA_eq hp_sub pair (fun _ => rfl) R rfl ?_ ?_ ?_ ?_
    · -- `hq0`: `hall_lt` gives `IsS1 hm w`, so `¬IsS2 hm w`, so `w.val 9 + w.val 10 + w.val 11 ≤ 1`!
      intro t1 t2 t3 hall_lt ht1 ht2 ht3 h12 h13 h23
      have hS1 : IsS1 hm w := by
        have h0 := hall_lt 0; have h1 := hall_lt 1; have h2 := hall_lt 2; have h3 := hall_lt 3
        rw [hpair_val 0] at h0; rw [hpair_val 1] at h1; rw [hpair_val 2] at h2; rw [hpair_val 3] at h3
        have e0 : a 0 = ⟨1, by omega⟩ := Fin.ext (ha_val 0)
        have e1 : a 1 = ⟨2, by omega⟩ := Fin.ext (ha_val 1)
        have e2 : a 2 = ⟨3, by omega⟩ := Fin.ext (ha_val 2)
        have e3 : a 3 = ⟨4, by omega⟩ := Fin.ext (ha_val 3)
        have f0 : p (Fin.rev 0) = ⟨8, by omega⟩ := Fin.ext (by dsimp [p])
        have f1 : p (Fin.rev 1) = ⟨7, by omega⟩ := Fin.ext (by dsimp [p])
        have f2 : p (Fin.rev 2) = ⟨6, by omega⟩ := Fin.ext (by dsimp [p])
        have f3 : p (Fin.rev 3) = ⟨5, by omega⟩ := Fin.ext (by dsimp [p])
        rw [e0, f0] at h0; rw [e1, f1] at h1; rw [e2, f2] at h2; rw [e3, f3] at h3
        exact ⟨h0, h1, h2, h3⟩
      have hnotS2 : ¬ IsS2 hm w := fun hS2 => hnotS1S2 ⟨hS1, hS2⟩
      unfold IsS2 at hnotS2; push_neg at hnotS2
      obtain ⟨u1, u2, u3, hu12, hu23, hset⟩ := sort_three h12 h13 h23
      have hu1R : u1 ∈ R := by
        have : u1 ∈ ({t1, t2, t3} : Finset (Fin m)) := by rw [← hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> assumption
      have hu1_9 : 9 ≤ u1.val := ht_ge9 u1 hu1R
      have hsum_eq : w.val t1 + w.val t2 + w.val t3 = w.val u1 + w.val u2 + w.val u3 := by
        have h1 : ∑ x ∈ ({t1, t2, t3} : Finset (Fin m)), w.val x = w.val t1 + w.val t2 + w.val t3 := by
          rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
        have h2 : ∑ x ∈ ({u1, u2, u3} : Finset (Fin m)), w.val x = w.val u1 + w.val u2 + w.val u3 := by
          rw [Finset.sum_insert (by simp [ne_of_lt hu12, ne_of_lt (lt_trans hu12 hu23)]),
            Finset.sum_pair (ne_of_lt hu23)]; ring
        rw [← h1, ← hset, h2]
      have hv1 : w.val u1 ≤ w.val ⟨9, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hu1_9)
      have hv2 : w.val u2 ≤ w.val ⟨10, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by have : u1.val < u2.val := hu12; omega))
      have hv3 : w.val u3 ≤ w.val ⟨11, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by have : u1.val < u2.val := hu12; have : u2.val < u3.val := hu23; omega))
      linarith
    · -- `hq1`
      intro i t1 t2 _ _ ht1 ht2 h12
      obtain ⟨u1, u2, hu12, hset⟩ := sort_two h12
      have hu1R : u1 ∈ R := by
        have : u1 ∈ ({t1, t2} : Finset (Fin m)) := by rw [← hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> assumption
      have hsum_eq : w.val t1 + w.val t2 = w.val u1 + w.val u2 := by
        have h1 : ∑ x ∈ ({t1, t2} : Finset (Fin m)), w.val x = w.val t1 + w.val t2 := Finset.sum_pair h12
        have h2 : ∑ x ∈ ({u1, u2} : Finset (Fin m)), w.val x = w.val u1 + w.val u2 := Finset.sum_pair (ne_of_lt hu12)
        rw [← h1, ← hset, h2]
      have hpy1 : p (Fin.rev i) < u1 := Fin.mk_lt_mk.mpr (by have := ht_ge9 u1 hu1R; dsimp [p]; omega)
      have hpig := pigeonhole_b_three hm w hR1 hR2 (b := a i) (y1 := p (Fin.rev i)) (y2 := u1) (y3 := u2)
        (by rw [ha_val i]; omega) (hidx i) hpy1 hu12
      rw [hpair_val i]; linarith
    · -- `hq2`
      intro i j t1 hij _ _ _ ht1
      have hpji : p (Fin.rev j) < p (Fin.rev i) := hp_mono (Fin.rev_lt_rev.mpr hij)
      have hpit : p (Fin.rev i) < t1 := Fin.mk_lt_mk.mpr (by have := ht_ge9 t1 ht1; dsimp [p]; omega)
      have hpig := pigeonhole_b_three hm w hR1 hR2 (b := a j) (y1 := p (Fin.rev j)) (y2 := p (Fin.rev i)) (y3 := t1)
        (by rw [ha_val j]; omega) (hidx j) hpji hpit
      have hai1 : w.val (a i) < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
      rw [hpair_val i, hpair_val j]; linarith
    · -- `hq3`
      intro i j k hij hjk _ _ _
      have hpkj : p (Fin.rev k) < p (Fin.rev j) := hp_mono (Fin.rev_lt_rev.mpr hjk)
      have hpji : p (Fin.rev j) < p (Fin.rev i) := hp_mono (Fin.rev_lt_rev.mpr hij)
      have hpig := pigeonhole_b_three hm w hR1 hR2 (b := a k) (y1 := p (Fin.rev k)) (y2 := p (Fin.rev j)) (y3 := p (Fin.rev i))
        (by rw [ha_val k]; omega) (hidx k) hpkj hpji
      have hai1 : w.val (a i) < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
      have haj1 : w.val (a j) < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
      rw [hpair_val i, hpair_val j, hpair_val k]; linarith

/-! ## Half B Theorem 3: Special Size-3 Bundles `{3, 10, 11}` and `{4, 8, 9}` -/

/-- Step 0 helper for `halfB_specialD3`: if an intact MMS cell contains exactly 1 anchor of `A`,
    peel it and fill the remaining 3 anchors greedily using R2. -/
private lemma halfB_peel_intact_cell {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6)
    (hR1 : w.val ⟨0, by omega⟩ < 1)
    (hR2 : w.val ⟨5, by omega⟩ + w.val ⟨6, by omega⟩ < 1)
    (D : Finset (Fin m)) (r0 : Fin m) (hr0 : r0.val < 5)
    (hDH1 : D ∩ H1 m = {r0}) (hDv : bundleVal w.val D < 1)
    (c : Fin 6) (hc_disj : Disjoint D (w.cell c))
    (hc_card : (w.cell c ∩ (H1 m \ {r0})).card = 1) :
    ∃ B : Fin 4 → Finset (Fin m),
      (∀ i j : Fin 4, i ≠ j → Disjoint (B i) (B j)) ∧
      Finset.univ.biUnion B = Finset.univ \ D ∧
      (∀ i : Fin 4, (B i ∩ (H1 m \ {r0})).card = 1) ∧
      (∀ i : Fin 4, 1 ≤ bundleVal w.val (B i)) := by
  set A : Finset (Fin m) := H1 m \ {r0}
  set B0 : Finset (Fin m) := w.cell c
  set A' : Finset (Fin m) := A \ B0
  set R' : Finset (Fin m) := (Finset.univ \ D) \ (B0 ∪ A')
  have hB0_sub : B0 ⊆ Finset.univ \ D := by
    intro x hx; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hc_disj hx⟩
  have hr0_H1 : r0 ∈ H1 m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩
  have hr0_D : r0 ∈ D := (Finset.mem_inter.mp (by rw [hDH1]; simp)).1
  have hA_sub : A ⊆ Finset.univ \ D := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxD => ?_⟩
    have hxI : x ∈ D ∩ H1 m := Finset.mem_inter.mpr ⟨hxD, (Finset.mem_sdiff.mp hx).1⟩
    rw [hDH1, Finset.mem_singleton] at hxI
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_singleton.mpr hxI)
  have hA_card : A.card = 4 := by
    dsimp only [A]
    rw [← sortedAnchor_image hm r0 hr0, Finset.card_image_of_injective _ (sortedAnchor_strictMono hm r0).injective]
    simp
  have hA'_card : A'.card = 3 := by
    have h1 := Finset.card_sdiff_add_card_inter A B0
    rw [Finset.inter_comm] at h1
    change A'.card + (B0 ∩ A).card = A.card at h1
    rw [hc_card, hA_card] at h1
    omega
  let LA := A'.sort (· ≤ ·)
  have hLAlen : LA.length = 3 := by rw [Finset.length_sort]; exact hA'_card
  have hLAnd : LA.Nodup := Finset.sort_nodup _ _
  rcases List.length_eq_three.mp hLAlen with ⟨x0, x1, x2, hLAeq⟩
  rw [hLAeq] at hLAnd
  have hx01 : x0 ≠ x1 := by simp [List.nodup_cons] at hLAnd; exact hLAnd.1.1
  have hx02 : x0 ≠ x2 := by simp [List.nodup_cons] at hLAnd; exact hLAnd.1.2
  have hx12 : x1 ≠ x2 := by simp [List.nodup_cons] at hLAnd; exact hLAnd.2
  have hA'eq : A' = {x0, x1, x2} := by ext x; rw [← Finset.mem_sort (· ≤ ·)]; change x ∈ LA ↔ _; rw [hLAeq]; simp
  have hR'_ge5 : ∀ x ∈ R', 5 ≤ x.val := by
    intro x hxR'
    have hxM := (Finset.mem_sdiff.mp hxR').1
    have hxnot := (Finset.mem_sdiff.mp hxR').2
    by_contra hlt5; push_neg at hlt5
    have hxH1 : x ∈ H1 m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt5⟩
    have hxr0 : x ≠ r0 := fun h => (Finset.mem_sdiff.mp hxM).2 (h ▸ hr0_D)
    have hxA : x ∈ A := Finset.mem_sdiff.mpr ⟨hxH1, Finset.mem_singleton.not.mpr hxr0⟩
    by_cases hxB0 : x ∈ B0
    · exact hxnot (Finset.mem_union_left _ hxB0)
    · exact hxnot (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxA, hxB0⟩))
  have hR'_pair_lt1 : ∀ x y : Fin m, x ∈ R' → y ∈ R' → x ≠ y → w.val x + w.val y < 1 := by
    intro x y hx hy hxy
    have hx5 := hR'_ge5 x hx; have hy5 := hR'_ge5 y hy
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
    · have h1 : w.val x ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hx5)
      have h2 : w.val y ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
      linarith
    · have h1 : w.val y ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr hy5)
      have h2 : w.val x ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
      linarith
  have hdisj_B0A' : Disjoint B0 A' := disjoint_sdiff_self_right
  have hsub_BA : B0 ∪ A' ⊆ Finset.univ \ D := Finset.union_subset hB0_sub (Finset.sdiff_subset.trans hA_sub)
  have hsum_A'R' : bundleVal w.val A' + bundleVal w.val R' = 5 - bundleVal w.val D := by
    have h1 : bundleVal w.val R' + bundleVal w.val (B0 ∪ A') = bundleVal w.val (Finset.univ \ D) :=
      Finset.sum_sdiff hsub_BA
    have h2 : bundleVal w.val (B0 ∪ A') = bundleVal w.val B0 + bundleVal w.val A' :=
      Finset.sum_union hdisj_B0A'
    have h3 : bundleVal w.val (Finset.univ \ D) + bundleVal w.val D = 6 := by
      have := Finset.sum_sdiff (Finset.subset_univ D) (f := w.val)
      have hu : bundleVal w.val Finset.univ = 6 := by simpa using w.sum_univ
      unfold bundleVal at *; linarith
    have hB0v : bundleVal w.val B0 = 1 := w.cell_val c
    linarith
  have hA'sum : bundleVal w.val A' = w.val x0 + w.val x1 + w.val x2 := by
    unfold bundleVal; rw [hA'eq, Finset.sum_insert (by simp [hx01, hx02]), Finset.sum_pair hx12]; ring
  have hx0_lt : w.val x0 < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
  have hx1_lt : w.val x1 < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
  have hx2_lt : w.val x2 < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
  have hdisj_x0 : Disjoint ({x0} : Finset (Fin m)) R' := by
    rw [Finset.disjoint_singleton_left]
    intro h; exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (by rw [hA'eq]; simp))
  have hdisj_x1 : Disjoint ({x1} : Finset (Fin m)) R' := by
    rw [Finset.disjoint_singleton_left]
    intro h; exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (by rw [hA'eq]; simp))
  have hdisj_x2 : Disjoint ({x2} : Finset (Fin m)) R' := by
    rw [Finset.disjoint_singleton_left]
    intro h; exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (by rw [hA'eq]; simp))
  have hge0 : 1 ≤ bundleVal w.val ({x0} ∪ R') := by
    rw [show bundleVal w.val ({x0} ∪ R') = w.val x0 + bundleVal w.val R' by
      unfold bundleVal; rw [Finset.sum_union hdisj_x0, Finset.sum_singleton]]
    linarith
  obtain ⟨T0, t0, hT0R', ht0T0, hT0ge, hT0lt⟩ :=
    exists_minimal_fill w.val {x0} R' hdisj_x0 (by simpa [bundleVal] using hx0_lt) hge0
  have h0eq : bundleVal w.val ({x0} ∪ T0) = w.val x0 + bundleVal w.val T0 := by
    unfold bundleVal; rw [Finset.sum_union (hdisj_x0.mono_right hT0R'), Finset.sum_singleton]
  have hR'split0 : bundleVal w.val (R' \ T0) + bundleVal w.val T0 = bundleVal w.val R' :=
    Finset.sum_sdiff hT0R'
  have hge1 : 1 ≤ bundleVal w.val ({x1} ∪ (R' \ T0)) := by
    rw [show bundleVal w.val ({x1} ∪ (R' \ T0)) = w.val x1 + bundleVal w.val (R' \ T0) by
      unfold bundleVal; rw [Finset.sum_union (hdisj_x1.mono_right Finset.sdiff_subset), Finset.sum_singleton]]
    have ht01 : w.val t0 ≤ 1 := w.val_le_one t0
    linarith
  obtain ⟨T1, t1, hT1R', ht1T1, hT1ge, hT1lt⟩ :=
    exists_minimal_fill w.val {x1} (R' \ T0) (hdisj_x1.mono_right Finset.sdiff_subset)
      (by simpa [bundleVal] using hx1_lt) hge1
  have h1eq : bundleVal w.val ({x1} ∪ T1) = w.val x1 + bundleVal w.val T1 := by
    unfold bundleVal; rw [Finset.sum_union (hdisj_x1.mono_right (hT1R'.trans Finset.sdiff_subset)), Finset.sum_singleton]
  have hR'split1 : bundleVal w.val ((R' \ T0) \ T1) + bundleVal w.val T1 = bundleVal w.val (R' \ T0) :=
    Finset.sum_sdiff hT1R'
  have ht01_ne : t0 ≠ t1 := fun h => (Finset.mem_sdiff.mp (hT1R' ht1T1)).2 (h ▸ ht0T0)
  have ht01_lt1 : w.val t0 + w.val t1 < 1 :=
    hR'_pair_lt1 t0 t1 (hT0R' ht0T0) (Finset.sdiff_subset (hT1R' ht1T1)) ht01_ne
  let T2 : Finset (Fin m) := (R' \ T0) \ T1
  let B : Fin 4 → Finset (Fin m) := ![B0, {x0} ∪ T0, {x1} ∪ T1, {x2} ∪ T2]
  have hB0_R' : Disjoint B0 R' :=
    disjoint_sdiff_self_right.mono_left Finset.subset_union_left
  have hT01_disj : Disjoint T0 T1 := disjoint_sdiff_self_right.mono_right hT1R'
  have hT02_disj : Disjoint T0 T2 := disjoint_sdiff_self_right.mono_right Finset.sdiff_subset
  have hT12_disj : Disjoint T1 T2 := disjoint_sdiff_self_right
  have hx0_B0 : Disjoint ({x0} : Finset (Fin m)) B0 := by
    rw [Finset.disjoint_singleton_left]; exact (Finset.mem_sdiff.mp (by rw [hA'eq]; simp : x0 ∈ A')).2
  have hx1_B0 : Disjoint ({x1} : Finset (Fin m)) B0 := by
    rw [Finset.disjoint_singleton_left]; exact (Finset.mem_sdiff.mp (by rw [hA'eq]; simp : x1 ∈ A')).2
  have hx2_B0 : Disjoint ({x2} : Finset (Fin m)) B0 := by
    rw [Finset.disjoint_singleton_left]; exact (Finset.mem_sdiff.mp (by rw [hA'eq]; simp : x2 ∈ A')).2
  have hcard_one : ∀ (x : Fin m) (T : Finset (Fin m)), x ∈ A' → T ⊆ R' → (({x} ∪ T) ∩ A).card = 1 := by
    intro x T hxA' hTR'
    have heq : ({x} ∪ T) ∩ A = {x} := by
      ext y; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨h | hyT, hyA⟩
        · exact h
        · have hy5 := hR'_ge5 y (hTR' hyT)
          have hyH1 := (Finset.mem_sdiff.mp hyA).1
          simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and] at hyH1; omega
      · rintro h; rw [h]; exact ⟨Or.inl rfl, (Finset.mem_sdiff.mp hxA').1⟩
    rw [heq, Finset.card_singleton]
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hT0_sub : T0 ⊆ R' := hT0R'
    have hT1_sub : T1 ⊆ R' := hT1R'.trans Finset.sdiff_subset
    have hT2_sub : T2 ⊆ R' := Finset.sdiff_subset.trans Finset.sdiff_subset
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Finset.disjoint_union_right.mpr ⟨hx0_B0.symm, hB0_R'.mono_right hT0_sub⟩
    · exact Finset.disjoint_union_right.mpr ⟨hx1_B0.symm, hB0_R'.mono_right hT1_sub⟩
    · exact Finset.disjoint_union_right.mpr ⟨hx2_B0.symm, hB0_R'.mono_right hT2_sub⟩
    · exact Finset.disjoint_union_left.mpr ⟨hx0_B0, hB0_R'.symm.mono_left hT0_sub⟩
    · exact absurd rfl hij
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hx01, hdisj_x0.mono_right hT1_sub⟩,
         Finset.disjoint_union_right.mpr ⟨hdisj_x1.symm.mono_left hT0_sub, hT01_disj⟩⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hx02, hdisj_x0.mono_right hT2_sub⟩,
         Finset.disjoint_union_right.mpr ⟨hdisj_x2.symm.mono_left hT0_sub, hT02_disj⟩⟩
    · exact Finset.disjoint_union_left.mpr ⟨hx1_B0, hB0_R'.symm.mono_left hT1_sub⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hx01.symm, hdisj_x1.mono_right hT0_sub⟩,
         Finset.disjoint_union_right.mpr ⟨hdisj_x0.symm.mono_left hT1_sub, hT01_disj.symm⟩⟩
    · exact absurd rfl hij
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hx12, hdisj_x1.mono_right hT2_sub⟩,
         Finset.disjoint_union_right.mpr ⟨hdisj_x2.symm.mono_left hT1_sub, hT12_disj⟩⟩
    · exact Finset.disjoint_union_left.mpr ⟨hx2_B0, hB0_R'.symm.mono_left hT2_sub⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hx02.symm, hdisj_x2.mono_right hT0_sub⟩,
         Finset.disjoint_union_right.mpr ⟨hdisj_x0.symm.mono_left hT2_sub, hT02_disj.symm⟩⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hx12.symm, hdisj_x2.mono_right hT1_sub⟩,
         Finset.disjoint_union_right.mpr ⟨hdisj_x1.symm.mono_left hT2_sub, hT12_disj.symm⟩⟩
    · exact absurd rfl hij
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact hB0_sub hi
      · rcases Finset.mem_union.mp hi with hx | hx
        · rw [Finset.mem_singleton.mp hx]; exact hA_sub (Finset.sdiff_subset (show x0 ∈ A' by rw [hA'eq]; simp))
        · exact (Finset.mem_sdiff.mp (hT0R' hx)).1
      · rcases Finset.mem_union.mp hi with hx | hx
        · rw [Finset.mem_singleton.mp hx]; exact hA_sub (Finset.sdiff_subset (show x1 ∈ A' by rw [hA'eq]; simp))
        · exact (Finset.mem_sdiff.mp (Finset.sdiff_subset (hT1R' hx))).1
      · rcases Finset.mem_union.mp hi with hx | hx
        · rw [Finset.mem_singleton.mp hx]; exact hA_sub (Finset.sdiff_subset (show x2 ∈ A' by rw [hA'eq]; simp))
        · exact (Finset.mem_sdiff.mp (Finset.sdiff_subset (Finset.sdiff_subset hx))).1
    · intro hxM
      by_cases hxB0 : x ∈ B0
      · exact ⟨0, hxB0⟩
      · by_cases hxA' : x ∈ A'
        · rw [hA'eq] at hxA'; simp only [Finset.mem_insert, Finset.mem_singleton] at hxA'
          rcases hxA' with rfl | rfl | rfl
          · exact ⟨1, by simp [B]⟩
          · exact ⟨2, by simp [B]⟩
          · exact ⟨3, by simp [B]⟩
        · have hxR' : x ∈ R' := Finset.mem_sdiff.mpr ⟨hxM, by simp [hxB0, hxA']⟩
          by_cases hxT0 : x ∈ T0
          · exact ⟨1, Finset.mem_union_right _ hxT0⟩
          · by_cases hxT1 : x ∈ T1
            · exact ⟨2, Finset.mem_union_right _ hxT1⟩
            · exact ⟨3, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxR', hxT0⟩, hxT1⟩)⟩
  · intro i
    fin_cases i
    · exact hc_card
    · exact hcard_one x0 T0 (by rw [hA'eq]; simp) hT0R'
    · exact hcard_one x1 T1 (by rw [hA'eq]; simp) (hT1R'.trans Finset.sdiff_subset)
    · exact hcard_one x2 T2 (by rw [hA'eq]; simp) (Finset.sdiff_subset.trans Finset.sdiff_subset)
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl
    · exact le_of_eq (w.cell_val c).symm
    · exact hT0ge
    · exact hT1ge
    · change 1 ≤ bundleVal w.val ({x2} ∪ T2)
      rw [show bundleVal w.val ({x2} ∪ T2) = w.val x2 + bundleVal w.val T2 by
        unfold bundleVal
        rw [Finset.sum_union (hdisj_x2.mono_right (Finset.sdiff_subset.trans Finset.sdiff_subset)), Finset.sum_singleton]]
      linarith

theorem halfB_specialD3 {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6)
    (hR1 : w.val ⟨0, by omega⟩ < 1)
    (hR2 : w.val ⟨5, by omega⟩ + w.val ⟨6, by omega⟩ < 1)
    (D : Finset (Fin m)) (r0 : Fin m) (hr0 : r0.val < 5)
    (hDH1 : D ∩ H1 m = {r0})
    (hDv : bundleVal w.val D < 1)
    (hD3 : IsSpecialD3 hm D) :
    ∃ B : Fin 4 → Finset (Fin m),
      (∀ i j : Fin 4, i ≠ j → Disjoint (B i) (B j)) ∧
      Finset.univ.biUnion B = Finset.univ \ D ∧
      (∀ i : Fin 4, (B i ∩ (H1 m \ {r0})).card = 1) ∧
      (∀ i : Fin 4, 1 ≤ bundleVal w.val (B i)) := by
  set A : Finset (Fin m) := H1 m \ {r0}
  -- Step 0: If any intact cell has exactly 1 anchor of `A`, peel it!
  by_cases hpeel : ∃ c : Fin 6, Disjoint D (w.cell c) ∧ (w.cell c ∩ A).card = 1
  · obtain ⟨c, hcd, hcc⟩ := hpeel
    exact halfB_peel_intact_cell hm w hR1 hR2 D r0 hr0 hDH1 hDv c hcd hcc
  push_neg at hpeel
  -- Step 1: Common cell-bound helper for `D = {r0, d1, d2}` with `d1, d2 ≤ 11`.
  have hr0_H1 : r0 ∈ H1 m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩
  have hstep1 : ∀ (d1 d2 : Fin m), D = {r0, d1, d2} →
      d1.val ≤ 11 → d2.val ≤ 11 → d1 ∉ A → d2 ∉ A →
      (∀ x ∈ A, w.val x + w.val ⟨11, by omega⟩ ≤ 1) ∧
      (∀ x ∈ A, w.cellOf x ≠ w.cellOf d1 → w.cellOf x ≠ w.cellOf d2 →
        w.val x + w.val ⟨5, by omega⟩ ≤ 1) ∧
      (∀ x y : Fin m, x ∈ A → y ∈ A → x ≠ y → w.cellOf x = w.cellOf y →
        w.val x + w.val ⟨5, by omega⟩ ≤ 1 ∧ w.val y + w.val ⟨5, by omega⟩ ≤ 1) ∧
      (∀ x y z : Fin m, x ∈ A → y ∈ A → z ∈ A → x ≠ y → x ≠ z → y ≠ z →
        w.val x + w.val ⟨5, by omega⟩ ≤ 1 ∨ w.val y + w.val ⟨5, by omega⟩ ≤ 1 ∨
        w.val z + w.val ⟨5, by omega⟩ ≤ 1) := by
    intro d1 d2 hDeq hd1_11 hd2_11 hd1A hd2A
    have hgood : ∀ x ∈ A, w.cellOf x ≠ w.cellOf d1 → w.cellOf x ≠ w.cellOf d2 →
        w.val x + w.val ⟨5, by omega⟩ ≤ 1 := by
      intro x hxA hxd1 hxd2
      by_cases hxr0 : w.cellOf x = w.cellOf r0
      · have hne : x ≠ r0 := fun h => (Finset.mem_sdiff.mp hxA).2 (Finset.mem_singleton.mpr h)
        have h1 := w.sum_pair_le_one_of_same_cell hne hxr0
        have h2 : w.val ⟨5, by omega⟩ ≤ w.val r0 := w.antitone (Fin.mk_le_mk.mpr (by omega))
        linarith
      · have hdisj : Disjoint D (w.cell (w.cellOf x)) := by
          rw [hDeq, Finset.disjoint_left]
          intro y hyD hyc
          have hy_eq : w.cellOf y = w.cellOf x := w.cellOf_eq_of_mem hyc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyD
          rcases hyD with rfl | rfl | rfl
          · exact hxr0 hy_eq.symm
          · exact hxd1 hy_eq.symm
          · exact hxd2 hy_eq.symm
        have hx_in : x ∈ w.cell (w.cellOf x) ∩ A := Finset.mem_inter.mpr ⟨w.mem_cellOf x, hxA⟩
        have hpos : 0 < (w.cell (w.cellOf x) ∩ A).card := Finset.card_pos.mpr ⟨x, hx_in⟩
        have hne1 := hpeel (w.cellOf x) hdisj
        have hge2 : 2 ≤ (w.cell (w.cellOf x) ∩ A).card := by omega
        obtain ⟨y, hy_in, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < (w.cell (w.cellOf x) ∩ A).card) x
        have hyc := (Finset.mem_inter.mp hy_in).1
        have hyA := (Finset.mem_inter.mp hy_in).2
        have h1 := w.sum_pair_le_one_of_same_cell (Ne.symm hyx) (w.cellOf_eq_of_mem hyc).symm
        have hy5 : y.val < 5 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyA).1).2
        have h2 : w.val ⟨5, by omega⟩ ≤ w.val y := w.antitone (Fin.mk_le_mk.mpr (by omega))
        linarith
    have hall11 : ∀ x ∈ A, w.val x + w.val ⟨11, by omega⟩ ≤ 1 := by
      intro x hxA
      by_cases h1 : w.cellOf x = w.cellOf d1
      · have hne : x ≠ d1 := fun h => hd1A (h ▸ hxA)
        have hp := w.sum_pair_le_one_of_same_cell hne h1
        have hle : w.val ⟨11, by omega⟩ ≤ w.val d1 := w.antitone (Fin.mk_le_mk.mpr hd1_11)
        linarith
      · by_cases h2 : w.cellOf x = w.cellOf d2
        · have hne : x ≠ d2 := fun h => hd2A (h ▸ hxA)
          have hp := w.sum_pair_le_one_of_same_cell hne h2
          have hle : w.val ⟨11, by omega⟩ ≤ w.val d2 := w.antitone (Fin.mk_le_mk.mpr hd2_11)
          linarith
        · have hg := hgood x hxA h1 h2
          have hle : w.val ⟨11, by omega⟩ ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
          linarith
    have hsame : ∀ x y : Fin m, x ∈ A → y ∈ A → x ≠ y → w.cellOf x = w.cellOf y →
        w.val x + w.val ⟨5, by omega⟩ ≤ 1 ∧ w.val y + w.val ⟨5, by omega⟩ ≤ 1 := by
      intro x y hxA hyA hxy hc
      have hp := w.sum_pair_le_one_of_same_cell hxy hc
      have hx5 : x.val < 5 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxA).1).2
      have hy5 : y.val < 5 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyA).1).2
      have h1 : w.val ⟨5, by omega⟩ ≤ w.val y := w.antitone (Fin.mk_le_mk.mpr (by omega))
      have h2 : w.val ⟨5, by omega⟩ ≤ w.val x := w.antitone (Fin.mk_le_mk.mpr (by omega))
      exact ⟨by linarith, by linarith⟩
    refine ⟨hall11, hgood, hsame, ?_⟩
    intro x y z hxA hyA hzA hxy hxz hyz
    by_cases hx1 : w.cellOf x = w.cellOf d1
    · by_cases hy1 : w.cellOf y = w.cellOf d1
      · exact Or.inl (hsame x y hxA hyA hxy (hx1.trans hy1.symm)).1
      · by_cases hy2 : w.cellOf y = w.cellOf d2
        · by_cases hz1 : w.cellOf z = w.cellOf d1
          · exact Or.inl (hsame x z hxA hzA hxz (hx1.trans hz1.symm)).1
          · by_cases hz2 : w.cellOf z = w.cellOf d2
            · exact Or.inr (Or.inl (hsame y z hyA hzA hyz (hy2.trans hz2.symm)).1)
            · exact Or.inr (Or.inr (hgood z hzA hz1 hz2))
        · exact Or.inr (Or.inl (hgood y hyA hy1 hy2))
    · by_cases hx2 : w.cellOf x = w.cellOf d2
      · by_cases hy2 : w.cellOf y = w.cellOf d2
        · exact Or.inl (hsame x y hxA hyA hxy (hx2.trans hy2.symm)).1
        · by_cases hy1 : w.cellOf y = w.cellOf d1
          · by_cases hz1 : w.cellOf z = w.cellOf d1
            · exact Or.inr (Or.inl (hsame y z hyA hzA hyz (hy1.trans hz1.symm)).1)
            · by_cases hz2 : w.cellOf z = w.cellOf d2
              · exact Or.inl (hsame x z hxA hzA hxz (hx2.trans hz2.symm)).1
              · exact Or.inr (Or.inr (hgood z hzA hz1 hz2))
          · exact Or.inr (Or.inl (hgood y hyA hy1 hy2))
      · exact Or.inl (hgood x hxA hx1 hx2)
  set P : Finset (Fin m) := (Finset.univ \ D) \ H1 m
  let a : Fin 4 → Fin m := sortedAnchor hm r0
  have ha_mono : StrictMono a := sortedAnchor_strictMono hm r0
  have hA_eq : Finset.univ.image a = A := sortedAnchor_image hm r0 hr0
  have haA : ∀ k : Fin 4, a k ∈ A := fun k => by rw [← hA_eq]; exact Finset.mem_image_of_mem a (Finset.mem_univ k)
  rcases hD3 with hD31011 | hD489
  · -- Case A: `D = {3, 10, 11}` (`r0 = 3`, `a = (0, 1, 2, 4)`, `p = (5, 6, 7, 8)`).
    have hr0_eq : r0 = ⟨3, by omega⟩ := by
      have h3in : (⟨3, by omega⟩ : Fin m) ∈ D ∩ H1 m := by
        rw [hD31011]; exact Finset.mem_inter.mpr ⟨by simp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
      rw [hDH1, Finset.mem_singleton] at h3in; exact h3in.symm
    obtain ⟨hall11, hgood, hsame, hthree⟩ := hstep1 ⟨10, by omega⟩ ⟨11, by omega⟩ (hr0_eq ▸ hD31011)
      (by dsimp; omega) (by dsimp; omega)
      (fun h => by have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2; dsimp at this; omega)
      (fun h => by have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2; dsimp at this; omega)
    let p : Fin 4 → Fin m := fun k => ⟨5 + k.val, by omega⟩
    have hp_mono : StrictMono p := fun i j hij => Fin.mk_lt_mk.mpr (by have : i.val < j.val := hij; omega)
    have hp_sub : Finset.univ.image p ⊆ P := by
      intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hD31011]; simp only [Finset.mem_insert, Finset.mem_singleton, p]
        intro h; rcases h with h | h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
      · simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, p]; omega
    set R : Finset (Fin m) := P \ Finset.univ.image p
    have ht_R : ∀ t ∈ R, t.val = 9 ∨ 12 ≤ t.val := by
      intro t htR
      have htP := (Finset.mem_sdiff.mp htR).1
      have htnotD := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp htP).1).2
      have ht5 : 5 ≤ t.val := by
        have := (Finset.mem_sdiff.mp htP).2
        simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this; exact this
      have ht_ge9 : 9 ≤ t.val := by
        by_contra hlt9
        exact (Finset.mem_sdiff.mp htR).2 (Finset.mem_image.mpr ⟨⟨t.val - 5, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [p]; omega)⟩)
      have hne10 : t.val ≠ 10 := fun h => htnotD (by have ht_eq : t = ⟨10, by omega⟩ := Fin.ext h; rw [ht_eq, hD31011]; simp)
      have hne11 : t.val ≠ 11 := fun h => htnotD (by have ht_eq : t = ⟨11, by omega⟩ := Fin.ext h; rw [ht_eq, hD31011]; simp)
      omega
    let pair : Fin 4 → Finset (Fin m) := fun k => {a k, p (Fin.rev k)}
    have hpair_val : ∀ k : Fin 4, bundleVal w.val (pair k) = w.val (a k) + w.val (p (Fin.rev k)) := by
      intro k
      have hne : a k ≠ p (Fin.rev k) := fun h => by
        have ha5 : (a k).val < 5 := by dsimp [a, sortedAnchor]; split_ifs <;> omega
        have := congrArg Fin.val h; dsimp [p] at this; omega
      unfold bundleVal; rw [Finset.sum_pair hne]
    have hDsum : bundleVal w.val D = w.val ⟨3, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ := by
      unfold bundleVal; rw [hD31011, Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_pair (by simp [Fin.ext_iff])]; ring
    refine algo_B_pure_pair hm w hR2 D r0 hr0_H1 hDH1 hDv a p ha_mono.injective hp_mono.injective
      hA_eq hp_sub pair (fun _ => rfl) R rfl ?_ ?_ ?_ ?_
    · -- `hq0`: `u1 < u2 < u3` in `R` -> `u1 ≥ 9 ≥ 3`, `u2 ≥ 12 ≥ 10`, `u3 ≥ 13 ≥ 11` -> `≤ v(D) < 1`!
      intro t1 t2 t3 _ ht1 ht2 ht3 h12 h13 h23
      obtain ⟨u1, u2, u3, hu12, hu23, hset⟩ := sort_three h12 h13 h23
      have huR : ∀ u ∈ ({u1, u2, u3} : Finset (Fin m)), u ∈ R := by
        intro u hu; rw [hset] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      have hu1R := ht_R u1 (huR u1 (by simp))
      have hu2R := ht_R u2 (huR u2 (by simp))
      have hu3R := ht_R u3 (huR u3 (by simp))
      have h1lt2 : u1.val < u2.val := hu12
      have h2lt3 : u2.val < u3.val := hu23
      have hsum_eq : w.val t1 + w.val t2 + w.val t3 = w.val u1 + w.val u2 + w.val u3 := by
        have h1 : ∑ x ∈ ({t1, t2, t3} : Finset (Fin m)), w.val x = w.val t1 + w.val t2 + w.val t3 := by
          rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
        have h2 : ∑ x ∈ ({u1, u2, u3} : Finset (Fin m)), w.val x = w.val u1 + w.val u2 + w.val u3 := by
          rw [Finset.sum_insert (by simp [ne_of_lt hu12, ne_of_lt (lt_trans hu12 hu23)]),
            Finset.sum_pair (ne_of_lt hu23)]; ring
        rw [← h1, ← hset, h2]
      have hv1 : w.val u1 ≤ w.val ⟨3, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
      have hv2 : w.val u2 ≤ w.val ⟨10, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
      have hv3 : w.val u3 ≤ w.val ⟨11, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
      linarith
    · -- `hq1`: `u1 < u2` in `R` -> `u2 ≥ 12 ≥ 11`, so `v(a i) + v(u2) ≤ 1` and `v(p (rev i)) + v(u1) < 1`!
      intro i t1 t2 _ _ ht1 ht2 h12
      obtain ⟨u1, u2, hu12, hset⟩ := sort_two h12
      have huR : ∀ u ∈ ({u1, u2} : Finset (Fin m)), u ∈ R := by
        intro u hu; rw [hset] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      have hu1R := ht_R u1 (huR u1 (by simp))
      have hu2R := ht_R u2 (huR u2 (by simp))
      have h1lt2 : u1.val < u2.val := hu12
      have hsum_eq : w.val t1 + w.val t2 = w.val u1 + w.val u2 := by
        have h1 : ∑ x ∈ ({t1, t2} : Finset (Fin m)), w.val x = w.val t1 + w.val t2 := Finset.sum_pair h12
        have h2 : ∑ x ∈ ({u1, u2} : Finset (Fin m)), w.val x = w.val u1 + w.val u2 := Finset.sum_pair (ne_of_lt hu12)
        rw [← h1, ← hset, h2]
      have h1 := hall11 (a i) (haA i)
      have hu2_11 : w.val u2 ≤ w.val ⟨11, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
      have hp_5 : w.val (p (Fin.rev i)) ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by dsimp [p]; omega))
      have hu1_6 : w.val u1 ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
      rw [hpair_val i]; linarith
    · -- `hq2`: `i < j`, `t1 ∈ R` (`t1 = 9` or `t1 ≥ 12`).
      intro i j t1 hij _ _ hU_lt ht1
      have hai1 : w.val (a i) < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
      have haj1 : w.val (a j) < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
      have hpij_lt1 : w.val (p (Fin.rev i)) + w.val (p (Fin.rev j)) < 1 := by
        have hlt : (p (Fin.rev j)).val < (p (Fin.rev i)).val := hp_mono (Fin.rev_lt_rev.mpr hij)
        have h1 : w.val (p (Fin.rev j)) ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by dsimp [p]; omega))
        have h2 : w.val (p (Fin.rev i)) ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by dsimp [p] at hlt ⊢; omega))
        linarith
      rcases ht_R t1 ht1 with ht9 | ht12
      · -- `t1 = 9`: check if either `a i` or `a j` satisfies `+ w.val 5 ≤ 1`.
        by_cases hgi : w.val (a i) + w.val ⟨5, by omega⟩ ≤ 1
        · have ht5 : w.val t1 ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
          rw [hpair_val i, hpair_val j]; linarith
        · by_cases hgj : w.val (a j) + w.val ⟨5, by omega⟩ ≤ 1
          · have ht5 : w.val t1 ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
            rw [hpair_val i, hpair_val j]; linarith
          · -- Both `a i` and `a j` are in `{c(10), c(11)}` with `c(a i) ≠ c(a j)`!
            have hc_neq : w.cellOf (a i) ≠ w.cellOf (a j) := fun hc =>
              hgi (hsame (a i) (a j) (haA i) (haA j) (ha_mono.injective.ne (ne_of_lt hij)) hc).1
            have hi_in : w.cellOf (a i) = w.cellOf ⟨10, by omega⟩ ∨ w.cellOf (a i) = w.cellOf ⟨11, by omega⟩ := by
              by_contra h; push_neg at h; exact hgi (hgood (a i) (haA i) h.1 h.2)
            have hj_in : w.cellOf (a j) = w.cellOf ⟨10, by omega⟩ ∨ w.cellOf (a j) = w.cellOf ⟨11, by omega⟩ := by
              by_contra h; push_neg at h; exact hgj (hgood (a j) (haA j) h.1 h.2)
            have hai_ne10 : a i ≠ ⟨10, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp [a, sortedAnchor] at this; split_ifs at this <;> omega
            have hai_ne11 : a i ≠ ⟨11, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp [a, sortedAnchor] at this; split_ifs at this <;> omega
            have haj_ne10 : a j ≠ ⟨10, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp [a, sortedAnchor] at this; split_ifs at this <;> omega
            have haj_ne11 : a j ≠ ⟨11, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp [a, sortedAnchor] at this; split_ifs at this <;> omega
            have hsum_cells : w.val (a i) + w.val (a j) + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ ≤ 2 := by
              rcases hi_in with hi10 | hi11 <;> rcases hj_in with hj10 | hj11
              · exact absurd (hi10.trans hj10.symm) hc_neq
              · have h1 := w.sum_pair_le_one_of_same_cell hai_ne10 hi10
                have h2 := w.sum_pair_le_one_of_same_cell haj_ne11 hj11
                linarith
              · have h1 := w.sum_pair_le_one_of_same_cell hai_ne11 hi11
                have h2 := w.sum_pair_le_one_of_same_cell haj_ne10 hj10
                linarith
              · exact absurd (hi11.trans hj11.symm) hc_neq
            -- Now case split on `(i, j)` (`i < j` in `Fin 4`):
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl
            · have : i.val < (0 : Fin 4).val := hij; omega
            · -- `j = 1`, so `i = 0`, `pair 2 = {2, 6} < 1`!
              have hi0 : i = 0 := Fin.ext (by have : i.val < (1 : Fin 4).val := hij; omega)
              subst hi0
              have hP2 : bundleVal w.val (pair 2) < 1 := hU_lt 2 (by decide) (by decide)
              rw [hpair_val 2] at hP2
              have ha2 : (a 2).val = 2 := by dsimp [a, sortedAnchor]; rw [hr0_eq]; simp
              have hp2 : (p (Fin.rev 2)).val = 6 := by dsimp [p]
              have h37 : w.val ⟨3, by omega⟩ + w.val (p (Fin.rev 1)) ≤ w.val (a 2) + w.val (p (Fin.rev 2)) := by
                have h1 : w.val ⟨3, by omega⟩ ≤ w.val (a 2) := w.antitone (show (a 2).val ≤ 3 by omega)
                have h2 : w.val (p (Fin.rev 1)) ≤ w.val (p (Fin.rev 2)) :=
                  w.antitone (Fin.mk_le_mk.mpr (by dsimp [p]; decide))
                linarith
              have h89 : w.val (p (Fin.rev 0)) + w.val t1 < 1 := by
                have h1 : w.val (p (Fin.rev 0)) ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by dsimp [p]; omega))
                have h2 : w.val t1 ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
                linarith
              simp only [hpair_val]; linarith
            · -- `j = 2`: `i ∈ {0, 1}`, so `k = if i = 0 then 1 else 0` has `pair k < 1`!
              have hk_lt : w.val (a 2) + w.val t1 < 1 := by
                fin_cases i
                · have hP1 := hU_lt 1 (by decide) (by decide)
                  rw [hpair_val 1] at hP1
                  have h1 : w.val (a 2) ≤ w.val (a 1) := w.antitone (le_of_lt (ha_mono (by decide)))
                  have h2 : w.val t1 ≤ w.val (p (Fin.rev 1)) := w.antitone (Fin.mk_le_mk.mpr (by dsimp [p]; omega))
                  linarith
                · have hP0 := hU_lt 0 (by decide) (by decide)
                  rw [hpair_val 0] at hP0
                  have h1 : w.val (a 2) ≤ w.val (a 0) := w.antitone (le_of_lt (ha_mono (by decide)))
                  have h2 : w.val t1 ≤ w.val (p (Fin.rev 0)) := w.antitone (Fin.mk_le_mk.mpr (by dsimp [p]; omega))
                  linarith
                · exact absurd hij (by decide)
                · exact absurd hij (by decide)
              simp only [hpair_val]; linarith
            · -- `j = 3`: `a 3 = 4`, `p (rev 3) = 5`, `p (rev i) > 5`, `t1 = 9` -> `pigeonhole_b_three`!
              have ha3 : (a 3).val = 4 := by dsimp [a, sortedAnchor]; rw [hr0_eq]; simp
              have hp3 : (p (Fin.rev 3)).val = 5 := by dsimp [p]
              have hp3i : p (Fin.rev 3) < p (Fin.rev i) := hp_mono (Fin.rev_lt_rev.mpr hij)
              have hpit : p (Fin.rev i) < t1 := Fin.mk_lt_mk.mpr (by dsimp [p]; omega)
              have hpig := pigeonhole_b_three hm w hR1 hR2 (b := a 3) (y1 := p (Fin.rev 3)) (y2 := p (Fin.rev i)) (y3 := t1)
                (by omega) (by omega) hp3i hpit
              simp only [hpair_val]; linarith
      · -- `12 ≤ t1.val`: `w.val (a i) + w.val t1 ≤ 1`!
        have h1 := hall11 (a i) (haA i)
        have ht11 : w.val t1 ≤ w.val ⟨11, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
        rw [hpair_val i, hpair_val j]; linarith
    · -- `hq3`: among `a i, a j, a k`, at least one satisfies `+ w.val 5 ≤ 1`!
      intro i j k hij hjk _ _ _
      have hai1 : w.val (a i) < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
      have haj1 : w.val (a j) < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
      have hak1 : w.val (a k) < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
      have hp_pair_lt : ∀ u v : Fin 4, u < v → w.val (p (Fin.rev u)) + w.val (p (Fin.rev v)) < 1 := by
        intro u v huv
        have hlt : (p (Fin.rev v)).val < (p (Fin.rev u)).val := hp_mono (Fin.rev_lt_rev.mpr huv)
        have h1 : w.val (p (Fin.rev v)) ≤ w.val ⟨5, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by dsimp [p]; omega))
        have h2 : w.val (p (Fin.rev u)) ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by dsimp [p] at hlt ⊢; omega))
        linarith
      have hp5 : ∀ u : Fin 4, w.val (p (Fin.rev u)) ≤ w.val ⟨5, by omega⟩ := fun u =>
        w.antitone (Fin.mk_le_mk.mpr (by dsimp [p]; omega))
      rcases hthree (a i) (a j) (a k) (haA i) (haA j) (haA k)
        (ha_mono.injective.ne (ne_of_lt hij))
        (ha_mono.injective.ne (ne_of_lt (lt_trans hij hjk)))
        (ha_mono.injective.ne (ne_of_lt hjk)) with h1 | h2 | h3
      · have := hp_pair_lt j k hjk; have := hp5 i; rw [hpair_val i, hpair_val j, hpair_val k]; linarith
      · have := hp_pair_lt i k (lt_trans hij hjk); have := hp5 j; rw [hpair_val i, hpair_val j, hpair_val k]; linarith
      · have := hp_pair_lt i j hij; have := hp5 k; rw [hpair_val i, hpair_val j, hpair_val k]; linarith
  · -- Case B: `D = {4, 8, 9}` (`r0 = 4`, `a = (0, 1, 2, 3)`, `p = (5, 6, 7, 10)`, every `t ∈ R` has `11 ≤ t.val`).
    have hr0_eq : r0 = ⟨4, by omega⟩ := by
      have h4in : (⟨4, by omega⟩ : Fin m) ∈ D ∩ H1 m := by
        rw [hD489]; exact Finset.mem_inter.mpr ⟨by simp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
      rw [hDH1, Finset.mem_singleton] at h4in; exact h4in.symm
    obtain ⟨hall11, _, _, hthree⟩ := hstep1 ⟨8, by omega⟩ ⟨9, by omega⟩ (hr0_eq ▸ hD489)
      (by dsimp; omega) (by dsimp; omega)
      (fun h => by have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2; dsimp at this; omega)
      (fun h => by have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2; dsimp at this; omega)
    let p : Fin 4 → Fin m := fun k => ⟨if k.val < 3 then 5 + k.val else 10, by split_ifs <;> omega⟩
    have hp_mono : StrictMono p := fun i j hij => by
      show (p i).val < (p j).val; dsimp [p]; have : i.val < j.val := hij; split_ifs <;> omega
    have hp_sub : Finset.univ.image p ⊆ P := by
      intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hD489]; simp only [Finset.mem_insert, Finset.mem_singleton, p]
        intro h; rcases h with h | h | h <;> (have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega)
      · simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, p]; split_ifs <;> omega
    set R : Finset (Fin m) := P \ Finset.univ.image p
    have ht_ge11 : ∀ t ∈ R, 11 ≤ t.val := by
      intro t htR
      have htP := (Finset.mem_sdiff.mp htR).1
      have htnotD := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp htP).1).2
      have ht5 : 5 ≤ t.val := by
        have := (Finset.mem_sdiff.mp htP).2
        simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this; exact this
      have hne8 : t.val ≠ 8 := fun h => htnotD (by have ht_eq : t = ⟨8, by omega⟩ := Fin.ext h; rw [ht_eq, hD489]; simp)
      have hne9 : t.val ≠ 9 := fun h => htnotD (by have ht_eq : t = ⟨9, by omega⟩ := Fin.ext h; rw [ht_eq, hD489]; simp)
      by_contra hlt11
      have hmem : t ∈ Finset.univ.image p := by
        rw [Finset.mem_image]
        by_cases ht10 : t.val = 10
        · exact ⟨3, Finset.mem_univ _, Fin.ext (by dsimp [p]; omega)⟩
        · exact ⟨⟨t.val - 5, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [p]; split_ifs <;> omega)⟩
      exact (Finset.mem_sdiff.mp htR).2 hmem
    let pair : Fin 4 → Finset (Fin m) := fun k => {a k, p (Fin.rev k)}
    have hpair_val : ∀ k : Fin 4, bundleVal w.val (pair k) = w.val (a k) + w.val (p (Fin.rev k)) := by
      intro k
      have hne : a k ≠ p (Fin.rev k) := fun h => by
        have ha5 : (a k).val < 5 := by dsimp [a, sortedAnchor]; split_ifs <;> omega
        have := congrArg Fin.val h; dsimp [p] at this; split_ifs at this <;> omega
      unfold bundleVal; rw [Finset.sum_pair hne]
    have hp5 : ∀ u : Fin 4, w.val (p (Fin.rev u)) ≤ w.val ⟨5, by omega⟩ := fun u =>
      w.antitone (Fin.mk_le_mk.mpr (by dsimp [p]; split_ifs <;> omega))
    have hp_pair_lt : ∀ u v : Fin 4, u < v → w.val (p (Fin.rev u)) + w.val (p (Fin.rev v)) < 1 := by
      intro u v huv
      have hlt : (p (Fin.rev v)).val < (p (Fin.rev u)).val := hp_mono (Fin.rev_lt_rev.mpr huv)
      have h1 := hp5 v
      have h2 : w.val (p (Fin.rev u)) ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by dsimp [p] at hlt ⊢; split_ifs at hlt ⊢ <;> omega))
      linarith
    refine algo_B_pure_pair hm w hR2 D r0 hr0_H1 hDH1 hDv a p ha_mono.injective hp_mono.injective
      hA_eq hp_sub pair (fun _ => rfl) R rfl ?_ ?_ ?_ ?_
    · -- `hq0`: `u1 < u2 < u3` in `R` -> `u1 ≥ 11, u2 ≥ 12, u3 ≥ 13`, `≤ w.val 10 + w.val 11 + w.val 12 ≤ 1`!
      intro t1 t2 t3 _ ht1 ht2 ht3 h12 h13 h23
      obtain ⟨u1, u2, u3, hu12, hu23, hset⟩ := sort_three h12 h13 h23
      have hu1R : u1 ∈ R := by
        have : u1 ∈ ({t1, t2, t3} : Finset (Fin m)) := by rw [← hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> assumption
      have hu1_11 : 11 ≤ u1.val := ht_ge11 u1 hu1R
      have hm13 : 13 ≤ m := by
        have : u1.val < u2.val := hu12; have : u2.val < u3.val := hu23; have := u3.isLt; omega
      have hsum_eq : w.val t1 + w.val t2 + w.val t3 = w.val u1 + w.val u2 + w.val u3 := by
        have h1 : ∑ x ∈ ({t1, t2, t3} : Finset (Fin m)), w.val x = w.val t1 + w.val t2 + w.val t3 := by
          rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
        have h2 : ∑ x ∈ ({u1, u2, u3} : Finset (Fin m)), w.val x = w.val u1 + w.val u2 + w.val u3 := by
          rw [Finset.sum_insert (by simp [ne_of_lt hu12, ne_of_lt (lt_trans hu12 hu23)]),
            Finset.sum_pair (ne_of_lt hu23)]; ring
        rw [← h1, ← hset, h2]
      have hpig := w.pigeonhole_three (by omega) (by omega : 2 * 6 < m)
      have hv1 : w.val u1 ≤ w.val ⟨10, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
      have hv2 : w.val u2 ≤ w.val ⟨11, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by have : u1.val < u2.val := hu12; omega))
      have hv3 : w.val u3 ≤ w.val ⟨12, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by have : u1.val < u2.val := hu12; have : u2.val < u3.val := hu23; omega))
      have h3le1 : w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ ≤ 1 := by simpa using hpig
      linarith
    · -- `hq1`: `u1 < u2` in `R` -> `u2 ≥ 12 ≥ 11` -> `v(a i) + v(u2) ≤ 1` and `v(p (rev i)) + v(u1) < 1`!
      intro i t1 t2 _ _ ht1 ht2 h12
      obtain ⟨u1, u2, hu12, hset⟩ := sort_two h12
      have hu1R : u1 ∈ R := by
        have : u1 ∈ ({t1, t2} : Finset (Fin m)) := by rw [← hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> assumption
      have hu1_11 : 11 ≤ u1.val := ht_ge11 u1 hu1R
      have hsum_eq : w.val t1 + w.val t2 = w.val u1 + w.val u2 := by
        have h1 : ∑ x ∈ ({t1, t2} : Finset (Fin m)), w.val x = w.val t1 + w.val t2 := Finset.sum_pair h12
        have h2 : ∑ x ∈ ({u1, u2} : Finset (Fin m)), w.val x = w.val u1 + w.val u2 := Finset.sum_pair (ne_of_lt hu12)
        rw [← h1, ← hset, h2]
      have h1 := hall11 (a i) (haA i)
      have hu2_11 : w.val u2 ≤ w.val ⟨11, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by have : u1.val < u2.val := hu12; omega))
      have hu1_6 : w.val u1 ≤ w.val ⟨6, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (by omega))
      have := hp5 i
      rw [hpair_val i]; linarith
    · -- `hq2`: `t1 ∈ R` has `11 ≤ t1.val` -> `v(a i) + v(t1) ≤ 1`, `v(a j) < 1`, `v(p (rev i)) + v(p (rev j)) < 1`!
      intro i j t1 hij _ _ _ ht1
      have h1 := hall11 (a i) (haA i)
      have ht11 : w.val t1 ≤ w.val ⟨11, by omega⟩ := w.antitone (Fin.mk_le_mk.mpr (ht_ge11 t1 ht1))
      have haj1 : w.val (a j) < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
      have := hp_pair_lt i j hij
      rw [hpair_val i, hpair_val j]; linarith
    · -- `hq3`
      intro i j k hij hjk _ _ _
      have hai1 : w.val (a i) < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
      have haj1 : w.val (a j) < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
      have hak1 : w.val (a k) < 1 := lt_of_le_of_lt (w.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hR1
      rcases hthree (a i) (a j) (a k) (haA i) (haA j) (haA k)
        (ha_mono.injective.ne (ne_of_lt hij))
        (ha_mono.injective.ne (ne_of_lt (lt_trans hij hjk)))
        (ha_mono.injective.ne (ne_of_lt hjk)) with h1 | h2 | h3
      · have := hp_pair_lt j k hjk; have := hp5 i; rw [hpair_val i, hpair_val j, hpair_val k]; linarith
      · have := hp_pair_lt i k (lt_trans hij hjk); have := hp5 j; rw [hpair_val i, hpair_val j, hpair_val k]; linarith
      · have := hp_pair_lt i j hij; have := hp5 k; rw [hpair_val i, hpair_val j, hpair_val k]; linarith

/-! ## Top-Level Half B Wrappers -/

theorem halfB_full_propR {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6)
    (hR1 : w.val ⟨0, by omega⟩ < 1)
    (hR2 : w.val ⟨5, by omega⟩ + w.val ⟨6, by omega⟩ < 1)
    (D : Finset (Fin m)) (r0 : Fin m) (hr0 : r0.val < 5)
    (hDH1 : D ∩ H1 m = {r0})
    (hDv : bundleVal w.val D < 1)
    (hR : HasFullPropR hm r0 D) :
    ∃ B : Fin 4 → Finset (Fin m),
      (∀ i j : Fin 4, i ≠ j → Disjoint (B i) (B j)) ∧
      Finset.univ.biUnion B = Finset.univ \ D ∧
      (∀ i : Fin 4, (B i ∩ (H1 m \ {r0})).card = 1) ∧
      (∀ i : Fin 4, 1 ≤ bundleVal w.val (B i)) := by
  rcases hR with hQ | hD3
  · exact halfB_propQ hm w hR1 hR2 D r0 hr0 hDH1 hDv hQ
  · exact halfB_specialD3 hm w hR1 hR2 D r0 hr0 hDH1 hDv hD3

theorem halfB_almost_propR {m : ℕ} (hm : 12 ≤ m) (w : UnitWitness m 6)
    (hR1 : w.val ⟨0, by omega⟩ < 1)
    (hR2 : w.val ⟨5, by omega⟩ + w.val ⟨6, by omega⟩ < 1)
    (hnotS1S2 : ¬ (IsS1 hm w ∧ IsS2 hm w))
    (D : Finset (Fin m)) (r0 : Fin m) (hr0 : r0.val < 5)
    (hDH1 : D ∩ H1 m = {r0})
    (hDv : bundleVal w.val D < 1)
    (hR : HasAlmostPropR hm r0 D) :
    ∃ B : Fin 4 → Finset (Fin m),
      (∀ i j : Fin 4, i ≠ j → Disjoint (B i) (B j)) ∧
      Finset.univ.biUnion B = Finset.univ \ D ∧
      (∀ i : Fin 4, (B i ∩ (H1 m \ {r0})).card = 1) ∧
      (∀ i : Fin 4, 1 ≤ bundleVal w.val (B i)) := by
  rcases hR with hFull | hr0_eq
  · exact halfB_full_propR hm w hR1 hR2 D r0 hr0 hDH1 hDv hFull
  · exact halfB_not_S1S2_r0 hm w hR1 hR2 hnotS1S2 D r0 hr0_eq hDH1 hDv

end OrdinalMMS5
