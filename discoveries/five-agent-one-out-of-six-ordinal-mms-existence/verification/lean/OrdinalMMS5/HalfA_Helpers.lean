import OrdinalMMS5.Defs
import OrdinalMMS5.BaseCases
import OrdinalMMS5.HalfB

namespace OrdinalMMS5

open Finset BigOperators

/-! ## Generic Cardinality-to-Sum Helpers for `UnitWitness` -/

/-- If `S ⊆ {g : Fin m | g.val < n}` has `k ≤ S.card`, then the sum of `w.val` over `S`
    is at least the sum of the `k` smallest values in `{0, ..., n - 1}`. -/
lemma sum_ge_tail_of_card {m d : ℕ} (w : UnitWitness m d) {S : Finset (Fin m)}
    {n k : ℕ} (hkn : k ≤ n) (hnm : n ≤ m) (hS_lt : ∀ g ∈ S, g.val < n)
    (hcard : k ≤ S.card) (hn : 0 < n := by omega) :
    (∑ i ∈ Finset.range k, w.val ⟨n - 1 - i, by omega⟩) ≤ bundleVal w.val S := by
  by_cases hk0 : k = 0
  · subst hk0; simp only [Finset.range_zero, Finset.sum_empty]
    exact Finset.sum_nonneg (fun _ _ => w.nonneg _)
  -- Sort `S` in increasing order of `.val` via `S.orderEmbOfFin rfl`.
  let emb : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
  have hmem : ∀ i : Fin S.card, emb i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
  have hsum_emb : bundleVal w.val S = ∑ i : Fin S.card, w.val (emb i) := by
    unfold bundleVal
    rw [← Finset.sum_image (f := w.val) (g := fun i : Fin S.card => emb i) (fun a _ b _ h => emb.injective h)]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hx => ⟨(S.orderIsoOfFin rfl).symm ⟨x, hx⟩, by
        change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩)).1 = x; simp⟩,
      fun ⟨i, hi⟩ => hi ▸ hmem i⟩
  rw [hsum_emb]
  -- Upper bound `emb (S.card - 1 - i)` by `n - 1 - i` for `i < k`.
  have hle_val : ∀ j : Fin S.card, (emb j).val + (S.card - 1 - j.val) ≤ n - 1 := by
    intro j
    have hlt_n : (emb ⟨S.card - 1, by omega⟩).val < n := hS_lt _ (hmem _)
    have hstep : ∀ a b : Fin S.card, a.val ≤ b.val → (emb a).val + (b.val - a.val) ≤ (emb b).val := by
      intro a b hab
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hab
      induction t generalizing b with
      | zero =>
        have : a = b := Fin.ext (by rw [ht, Nat.add_zero])
        subst this; omega
      | succ t ih =>
        have hb0 : 0 < b.val := by omega
        let b' : Fin S.card := ⟨b.val - 1, by omega⟩
        have hb'_val : b'.val = b.val - 1 := rfl
        have hab' : a.val ≤ b'.val := by rw [hb'_val]; omega
        have h1 := ih b' hab' (by rw [hb'_val]; omega)
        have hlt : emb b' < emb b := emb.strictMono (show b'.val < b.val by rw [hb'_val]; omega)
        have hlt_val : (emb b').val < (emb b).val := hlt
        rw [hb'_val] at h1
        omega
    have h1 := hstep j ⟨S.card - 1, by omega⟩ (by dsimp only; omega)
    dsimp only at h1
    omega
  -- Map `i ∈ range k` injectively to `⟨S.card - 1 - i, _⟩ : Fin S.card`.
  let f : ℕ → Fin S.card := fun i => if hi : i < k then ⟨S.card - 1 - i, by omega⟩ else ⟨0, by omega⟩
  have hf_inj : Set.InjOn f (Finset.range k : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    simp only [f, dif_pos ha, dif_pos hb, Fin.mk.injEq] at hab
    omega
  have hsum_le : ∑ i ∈ Finset.range k, w.val (emb (f i)) ≤ ∑ j : Fin S.card, w.val (emb j) := by
    rw [← Finset.sum_image (f := fun j : Fin S.card => w.val (emb j)) (g := f) (fun a ha b hb h => hf_inj ha hb h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => w.nonneg _)
  refine le_trans ?_ hsum_le
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hik : i < k := Finset.mem_range.mp hi
  simp only [f, dif_pos hik]
  have hbound := hle_val ⟨S.card - 1 - i, by omega⟩
  dsimp only at hbound
  have hval_le : (emb ⟨S.card - 1 - i, by omega⟩).val ≤ n - 1 - i := by omega
  exact w.antitone (Fin.mk_le_mk.mpr hval_le)

/-- Variant with one forced small-index element `x ∈ S` (`x.val ≤ a`) plus `k - 1` other elements
    in `{0, ..., n - 1}`. -/
lemma sum_ge_forced_tail_of_card {m d : ℕ} (w : UnitWitness m d) {S : Finset (Fin m)}
    {n k a : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hnm : n ≤ m) (hS_lt : ∀ g ∈ S, g.val < n)
    (hcard : k ≤ S.card) {x : Fin m} (hxS : x ∈ S) (hxa : x.val ≤ a) (han : a < m) :
    w.val ⟨a, han⟩ + (∑ i ∈ Finset.range (k - 1), w.val ⟨n - 1 - i, by omega⟩) ≤
      bundleVal w.val S := by
  have hcard' : k - 1 ≤ (S.erase x).card := by
    rw [Finset.card_erase_of_mem hxS]; omega
  have hsub := sum_ge_tail_of_card w (S := S.erase x) (n := n) (k := k - 1) (by omega) hnm
    (fun g hg => hS_lt g (Finset.mem_of_mem_erase hg)) hcard'
  have hx_ge : w.val ⟨a, han⟩ ≤ w.val x := w.antitone (Fin.mk_le_mk.mpr hxa)
  have hsplit : bundleVal w.val S = w.val x + bundleVal w.val (S.erase x) := by
    unfold bundleVal
    rw [← Finset.add_sum_erase _ _ hxS]
  linarith

/-! ## 6-Cell Combinatorial Lemmas -/

/-- **Top-Split Triple Lemma**: For `a ≤ 4` and `12 - a ≤ m` (`w : UnitWitness m 6`),
    either `w.val a + w.val (11 - a) ≤ 1` or `w.val (9 - a) + w.val (10 - a) + w.val (11 - a) ≤ 1`. -/
lemma top_split_triple {m : ℕ} (w : UnitWitness m 6) (a : ℕ) (ha : a ≤ 4) (hm : 12 - a ≤ m) :
    w.val ⟨a, by omega⟩ + w.val ⟨11 - a, by omega⟩ ≤ 1 ∨
    w.val ⟨9 - a, by omega⟩ + w.val ⟨10 - a, by omega⟩ + w.val ⟨11 - a, by omega⟩ ≤ 1 := by
  let P : Finset (Fin m) := Finset.univ.filter (fun g : Fin m => g.val < 12 - a)
  have hP_card : P.card = 12 - a := by
    have hbij : P = (Finset.range (12 - a)).attach.image (fun x =>
        ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
      ext g
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      exact ⟨fun hg => ⟨g.val, Finset.mem_range.mpr hg, rfl⟩,
        fun ⟨k, hk, heq⟩ => by rw [← heq]; exact Finset.mem_range.mp hk⟩
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => by
      apply Subtype.ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
  by_cases h3 : ∃ c : Fin 6, 3 ≤ (P ∩ w.cell c).card
  · right
    obtain ⟨c, hc⟩ := h3
    have hle := sum_ge_tail_of_card w (S := P ∩ w.cell c) (n := 12 - a) (k := 3) (by omega) hm
      (fun g hg => (Finset.mem_filter.mp (Finset.mem_inter.mp hg).1).2) hc
    have hcell : bundleVal w.val (P ∩ w.cell c) ≤ 1 := by
      calc bundleVal w.val (P ∩ w.cell c) ≤ bundleVal w.val (w.cell c) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
        _ = 1 := w.cell_val c
    have hsum3 : (∑ i ∈ Finset.range 3, w.val ⟨12 - a - 1 - i, by omega⟩) =
        w.val ⟨9 - a, by omega⟩ + w.val ⟨10 - a, by omega⟩ + w.val ⟨11 - a, by omega⟩ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      have h0 : (⟨12 - a - 1 - 0, by omega⟩ : Fin m) = ⟨11 - a, by omega⟩ := Fin.ext (by try dsimp; try omega)
      have h1 : (⟨12 - a - 1 - 1, by omega⟩ : Fin m) = ⟨10 - a, by omega⟩ := Fin.ext (by try dsimp; try omega)
      have h2 : (⟨12 - a - 1 - 2, by omega⟩ : Fin m) = ⟨9 - a, by omega⟩ := Fin.ext (by try dsimp; try omega)
      rw [h0, h1, h2]; ring
    linarith
  · left
    push_neg at h3
    -- Every cell has `≤ 2` items of `P`, and `∑_c |P ∩ cell c| = 12 - a`, so at most `a` cells have `≤ 1` item.
    let Small := Finset.univ.filter (fun c : Fin 6 => (P ∩ w.cell c).card ≤ 1)
    have hsum_cells : ∑ c : Fin 6, (P ∩ w.cell c).card = 12 - a := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (w.cell_part.1 i j hij))]
      have hcov : Finset.univ.biUnion (fun c : Fin 6 => P ∩ w.cell c) = P := by
        ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        exact ⟨fun ⟨_, hg, _⟩ => hg, fun hg => ⟨w.cellOf g, hg, w.mem_cellOf g⟩⟩
      rw [hcov, hP_card]
    have hsum_ub : ∑ c : Fin 6, (P ∩ w.cell c).card ≤ 12 - Small.card := by
      have h1 : ∑ c : Fin 6, (P ∩ w.cell c).card =
          (∑ c ∈ Small, (P ∩ w.cell c).card) + (∑ c ∈ Finset.univ \ Small, (P ∩ w.cell c).card) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ Small)]; ring
      have hS1 : ∑ c ∈ Small, (P ∩ w.cell c).card ≤ Small.card := by
        calc ∑ c ∈ Small, (P ∩ w.cell c).card ≤ ∑ _c ∈ Small, 1 :=
              Finset.sum_le_sum (fun c hc => (Finset.mem_filter.mp hc).2)
          _ = Small.card := by simp
      have hS2 : ∑ c ∈ Finset.univ \ Small, (P ∩ w.cell c).card ≤ 2 * (6 - Small.card) := by
        calc ∑ c ∈ Finset.univ \ Small, (P ∩ w.cell c).card
            ≤ ∑ _c ∈ Finset.univ \ Small, 2 := Finset.sum_le_sum (fun c _ => by have := h3 c; omega)
          _ = 2 * (Finset.univ \ Small).card := by simp [mul_comm]
          _ = 2 * (6 - Small.card) := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ Small), Finset.card_univ, Fintype.card_fin]
      have hScard : Small.card ≤ 6 := (Finset.card_le_univ Small).trans (by simp)
      omega
    have hSmall_le : Small.card ≤ a := by omega
    -- Among `{0, ..., a}` (size `a + 1`), at least one `x` is NOT in `Small` (or two share a cell in `Small`, impossible since `Small` cells have `≤ 1` item of `P`).
    let Top : Finset (Fin m) := Finset.univ.filter (fun g : Fin m => g.val ≤ a)
    have hTop_card : Top.card = a + 1 := by
      have hbij : Top = (Finset.range (a + 1)).attach.image (fun x =>
          ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
        ext g
        simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists]
        exact ⟨fun hg => ⟨g.val, Finset.mem_range.mpr (by omega), rfl⟩,
          fun ⟨k, hk, heq⟩ => by rw [← heq]; have := Finset.mem_range.mp hk; dsimp; omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => by
        apply Subtype.ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
    have hex_ge2 : ∃ x ∈ Top, 2 ≤ (P ∩ w.cell (w.cellOf x)).card := by
      by_contra hall
      push_neg at hall
      have himg_sub : Top.image w.cellOf ⊆ Small := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hall x hx; omega⟩
      have hinj : Set.InjOn w.cellOf (Top : Set (Fin m)) := by
        intro x hx y hy hxy
        by_contra hne
        have hsub : ({x, y} : Finset (Fin m)) ⊆ P ∩ w.cell (w.cellOf x) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with hzx | hz
          · rw [hzx]
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hx).2; omega⟩, w.mem_cellOf x⟩
          · rw [Finset.mem_singleton.mp hz]
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hy).2; omega⟩, hxy ▸ w.mem_cellOf y⟩
        have h2 : 2 ≤ (P ∩ w.cell (w.cellOf x)).card := by
          calc 2 = ({x, y} : Finset (Fin m)).card := (Finset.card_pair hne).symm
            _ ≤ (P ∩ w.cell (w.cellOf x)).card := Finset.card_le_card hsub
        have := hall x hx; omega
      have hcard_img : (Top.image w.cellOf).card = a + 1 := by
        rw [Finset.card_image_of_injOn hinj, hTop_card]
      have := Finset.card_le_card himg_sub
      omega
    obtain ⟨x, hxTop, hx2⟩ := hex_ge2
    have hxP : x ∈ P ∩ w.cell (w.cellOf x) :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hxTop).2; omega⟩, w.mem_cellOf x⟩
    have hle := sum_ge_forced_tail_of_card w (S := P ∩ w.cell (w.cellOf x)) (n := 12 - a)
      (k := 2) (a := a) (by omega) (by omega) hm
      (fun g hg => (Finset.mem_filter.mp (Finset.mem_inter.mp hg).1).2) hx2 hxP
      (Finset.mem_filter.mp hxTop).2 (by omega)
    have hcell : bundleVal w.val (P ∩ w.cell (w.cellOf x)) ≤ 1 := by
      calc bundleVal w.val (P ∩ w.cell (w.cellOf x)) ≤ bundleVal w.val (w.cell (w.cellOf x)) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
        _ = 1 := w.cell_val (w.cellOf x)
    have hsum1 : (∑ i ∈ Finset.range (2 - 1), w.val ⟨12 - a - 1 - i, by omega⟩) =
        w.val ⟨11 - a, by omega⟩ := by
      simp only [Nat.reduceSub, Finset.sum_range_one]
      congr 1; exact Fin.ext (by try dsimp; try omega)
    linarith

/-- **Not-S1 Triple Bound**: For `13 ≤ m`, `1 ≤ r0 ≤ 4`, if `1 < w.val r0 + w.val (9 - r0)`,
    then `w.val (9 - r0) + w.val 11 + w.val 12 ≤ 1`. -/
lemma not_S1_triple_bound {m : ℕ} (hm : 13 ≤ m) (w : UnitWitness m 6)
    (r0 : ℕ) (hr1 : 1 ≤ r0) (hr4 : r0 ≤ 4)
    (hgt : 1 < w.val ⟨r0, by omega⟩ + w.val ⟨9 - r0, by omega⟩) :
    w.val ⟨9 - r0, by omega⟩ + w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ ≤ 1 := by
  let Top : Finset (Fin m) := Finset.univ.filter (fun g : Fin m => g.val ≤ r0)
  let Mid : Finset (Fin m) := Finset.univ.filter (fun g : Fin m => r0 < g.val ∧ g.val ≤ 9 - r0)
  let All13 : Finset (Fin m) := Finset.univ.filter (fun g : Fin m => g.val < 13)
  have hTop_card : Top.card = r0 + 1 := by
    have hbij : Top = (Finset.range (r0 + 1)).attach.image (fun x =>
        ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
      ext g
      simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      exact ⟨fun hg => ⟨g.val, Finset.mem_range.mpr (by omega), rfl⟩,
        fun ⟨k, hk, heq⟩ => by rw [← heq]; have := Finset.mem_range.mp hk; dsimp; omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => by
      apply Subtype.ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
  have hMid_card : Mid.card = 9 - 2 * r0 := by
    have hbij : Mid = (Finset.Ioc r0 (9 - r0)).attach.image (fun x =>
        ⟨x.1, by have := (Finset.mem_Ioc.mp x.2).2; omega⟩) := by
      ext g
      simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_Ioc]
      exact ⟨fun hg => ⟨g.val, hg, rfl⟩, fun ⟨k, hk, heq⟩ => by rw [← heq]; exact hk⟩
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => by
      apply Subtype.ext; exact congrArg Fin.val h), Finset.card_attach, Nat.card_Ioc]
    omega
  have hAll13_card : All13.card = 13 := by
    have hbij : All13 = (Finset.range 13).attach.image (fun x =>
        ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
      ext g
      simp only [All13, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      exact ⟨fun hg => ⟨g.val, Finset.mem_range.mpr hg, rfl⟩,
        fun ⟨k, hk, heq⟩ => by rw [← heq]; exact Finset.mem_range.mp hk⟩
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => by
      apply Subtype.ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
  -- No element of `Top` can share a cell with any other element of `Top ∪ Mid`.
  have hno_share : ∀ x ∈ Top, ∀ y : Fin m, y.val ≤ 9 - r0 → x ≠ y → w.cellOf x ≠ w.cellOf y := by
    intro x hx y hy hne hc
    have hsum := w.sum_pair_le_one_of_same_cell hne hc
    have h1 : w.val ⟨r0, by omega⟩ ≤ w.val x := w.antitone (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hx).2)
    have h2 : w.val ⟨9 - r0, by omega⟩ ≤ w.val y := w.antitone (Fin.mk_le_mk.mpr hy)
    linarith
  let Ctop : Finset (Fin 6) := Top.image w.cellOf
  let Cbot : Finset (Fin 6) := Finset.univ \ Ctop
  have hCtop_card : Ctop.card = r0 + 1 := by
    rw [Finset.card_image_of_injOn (fun x hx y hy hxy => by
      by_contra hne
      exact hno_share x hx y (by have := (Finset.mem_filter.mp hy).2; omega) hne hxy), hTop_card]
  have hCbot_card : Cbot.card = 5 - r0 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ Ctop), Finset.card_univ,
      Fintype.card_fin, hCtop_card]; omega
  have hMid_in_Cbot : ∀ y ∈ Mid, w.cellOf y ∈ Cbot := by
    intro y hy
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hxy⟩
    have hne : x ≠ y := by
      intro heq; subst heq
      have h1 := (Finset.mem_filter.mp hx).2
      have h2 := (Finset.mem_filter.mp hy).2.1
      omega
    exact hno_share x hx y (Finset.mem_filter.mp hy).2.2 hne hxy
  -- Case A: some `c ∈ Ctop` has `≥ 3` items in `All13`.
  by_cases htop3 : ∃ c ∈ Ctop, 3 ≤ (All13 ∩ w.cell c).card
  · obtain ⟨c, hcTop, hc3⟩ := htop3
    rcases Finset.mem_image.mp hcTop with ⟨x, hxTop, rfl⟩
    have hxMem : x ∈ All13 ∩ w.cell (w.cellOf x) :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hxTop).2; omega⟩, w.mem_cellOf x⟩
    have hle := sum_ge_forced_tail_of_card w (S := All13 ∩ w.cell (w.cellOf x)) (n := 13)
      (k := 3) (a := 9 - r0) (by omega) (by omega) hm
      (fun g hg => (Finset.mem_filter.mp (Finset.mem_inter.mp hg).1).2) hc3 hxMem
      (by have := (Finset.mem_filter.mp hxTop).2; omega) (by omega)
    have hcell : bundleVal w.val (All13 ∩ w.cell (w.cellOf x)) ≤ 1 := by
      calc bundleVal w.val (All13 ∩ w.cell (w.cellOf x)) ≤ bundleVal w.val (w.cell (w.cellOf x)) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
        _ = 1 := w.cell_val (w.cellOf x)
    have hsum2 : (∑ i ∈ Finset.range (3 - 1), w.val ⟨13 - 1 - i, by omega⟩) =
        w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ := by
      simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero]
      have h0 : (⟨13 - 1 - 0, by omega⟩ : Fin m) = ⟨12, by omega⟩ := Fin.ext (by try dsimp; try omega)
      have h1 : (⟨13 - 1 - 1, by omega⟩ : Fin m) = ⟨11, by omega⟩ := Fin.ext (by try dsimp; try omega)
      rw [h0, h1]; ring
    linarith
  · -- Case B: every `c ∈ Ctop` has `≤ 2` items in `All13`, so some `c* ∈ Cbot` has `≥ 3` items in `All13`.
    push_neg at htop3
    have hsum_all : ∑ c : Fin 6, (All13 ∩ w.cell c).card = 13 := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (w.cell_part.1 i j hij))]
      have hcov : Finset.univ.biUnion (fun c : Fin 6 => All13 ∩ w.cell c) = All13 := by
        ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        exact ⟨fun ⟨_, hg, _⟩ => hg, fun hg => ⟨w.cellOf g, hg, w.mem_cellOf g⟩⟩
      rw [hcov, hAll13_card]
    have hsplit : ∑ c : Fin 6, (All13 ∩ w.cell c).card =
        (∑ c ∈ Ctop, (All13 ∩ w.cell c).card) + (∑ c ∈ Cbot, (All13 ∩ w.cell c).card) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ Ctop)]; ring
    have htop_le : ∑ c ∈ Ctop, (All13 ∩ w.cell c).card ≤ 2 * (r0 + 1) := by
      calc ∑ c ∈ Ctop, (All13 ∩ w.cell c).card ≤ ∑ _c ∈ Ctop, 2 :=
            Finset.sum_le_sum (fun c hc => by have := htop3 c hc; omega)
        _ = 2 * Ctop.card := by simp [mul_comm]
        _ = 2 * (r0 + 1) := by rw [hCtop_card]
    have hbot_ge : 11 - 2 * r0 ≤ ∑ c ∈ Cbot, (All13 ∩ w.cell c).card := by omega
    have hex_bot3 : ∃ c ∈ Cbot, 3 ≤ (All13 ∩ w.cell c).card := by
      by_contra hall
      push_neg at hall
      have hle : ∑ c ∈ Cbot, (All13 ∩ w.cell c).card ≤ 2 * (5 - r0) := by
        calc ∑ c ∈ Cbot, (All13 ∩ w.cell c).card ≤ ∑ _c ∈ Cbot, 2 :=
              Finset.sum_le_sum (fun c hc => by have := hall c hc; omega)
          _ = 2 * Cbot.card := by simp [mul_comm]
          _ = 2 * (5 - r0) := by rw [hCbot_card]
      omega
    obtain ⟨cStar, hcStar_bot, hcStar3⟩ := hex_bot3
    by_cases hmid : ∃ x ∈ Mid, x ∈ w.cell cStar
    · obtain ⟨x, hxMid, hxCell⟩ := hmid
      have hxMem : x ∈ All13 ∩ w.cell cStar :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hxMid).2.2; omega⟩, hxCell⟩
      have hle := sum_ge_forced_tail_of_card w (S := All13 ∩ w.cell cStar) (n := 13)
        (k := 3) (a := 9 - r0) (by omega) (by omega) hm
        (fun g hg => (Finset.mem_filter.mp (Finset.mem_inter.mp hg).1).2) hcStar3 hxMem
        (Finset.mem_filter.mp hxMid).2.2 (by omega)
      have hcell : bundleVal w.val (All13 ∩ w.cell cStar) ≤ 1 := by
        calc bundleVal w.val (All13 ∩ w.cell cStar) ≤ bundleVal w.val (w.cell cStar) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
          _ = 1 := w.cell_val cStar
      have hsum2 : (∑ i ∈ Finset.range (3 - 1), w.val ⟨13 - 1 - i, by omega⟩) =
          w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ := by
        simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero]
        have h0 : (⟨13 - 1 - 0, by omega⟩ : Fin m) = ⟨12, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h1 : (⟨13 - 1 - 1, by omega⟩ : Fin m) = ⟨11, by omega⟩ := Fin.ext (by try dsimp; try omega)
        rw [h0, h1]; ring
      linarith
    · -- All `9 - 2 * r0` items of `Mid` lie in `Cbot.erase cStar` (size `4 - r0`), so some cell has `≥ 3` of `Mid`!
      push_neg at hmid
      let Cbot' := Cbot.erase cStar
      have hCbot'_card : Cbot'.card = 4 - r0 := by
        rw [Finset.card_erase_of_mem hcStar_bot, hCbot_card]; omega
      have hMid_sum : ∑ c ∈ Cbot', (Mid ∩ w.cell c).card = 9 - 2 * r0 := by
        rw [← Finset.card_biUnion (fun i _ j _ hij =>
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (w.cell_part.1 i j hij))]
        have hcov : Cbot'.biUnion (fun c => Mid ∩ w.cell c) = Mid := by
          ext g
          simp only [Finset.mem_biUnion, Finset.mem_inter]
          refine ⟨fun ⟨_, _, hg, _⟩ => hg, fun hg => ⟨w.cellOf g, ?_, hg, w.mem_cellOf g⟩⟩
          rw [Finset.mem_erase]
          refine ⟨fun heq => hmid g hg (heq ▸ w.mem_cellOf g), hMid_in_Cbot g hg⟩
        rw [hcov, hMid_card]
      have hex_mid3 : ∃ c ∈ Cbot', 3 ≤ (Mid ∩ w.cell c).card := by
        by_contra hall
        push_neg at hall
        have hle : ∑ c ∈ Cbot', (Mid ∩ w.cell c).card ≤ 2 * (4 - r0) := by
          calc ∑ c ∈ Cbot', (Mid ∩ w.cell c).card ≤ ∑ _c ∈ Cbot', 2 :=
                Finset.sum_le_sum (fun c hc => by have := hall c hc; omega)
            _ = 2 * Cbot'.card := by simp [mul_comm]
            _ = 2 * (4 - r0) := by rw [hCbot'_card]
        omega
      obtain ⟨c', _, hc'3⟩ := hex_mid3
      have hle := sum_ge_tail_of_card w (S := Mid ∩ w.cell c') (n := 10 - r0) (k := 3)
        (by omega) (by omega)
        (fun g hg => by have := (Finset.mem_filter.mp (Finset.mem_inter.mp hg).1).2.2; omega) hc'3
      have hcell : bundleVal w.val (Mid ∩ w.cell c') ≤ 1 := by
        calc bundleVal w.val (Mid ∩ w.cell c') ≤ bundleVal w.val (w.cell c') :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
          _ = 1 := w.cell_val c'
      have h0 : w.val ⟨9 - r0, by omega⟩ ≤ w.val ⟨10 - r0 - 1 - 0, by omega⟩ :=
        w.antitone (Fin.mk_le_mk.mpr (by omega))
      have h1 : w.val ⟨11, by omega⟩ ≤ w.val ⟨10 - r0 - 1 - 1, by omega⟩ :=
        w.antitone (Fin.mk_le_mk.mpr (by omega))
      have h2 : w.val ⟨12, by omega⟩ ≤ w.val ⟨10 - r0 - 1 - 2, by omega⟩ :=
        w.antitone (Fin.mk_le_mk.mpr (by omega))
      have hsum3 : (∑ i ∈ Finset.range 3, w.val ⟨10 - r0 - 1 - i, by omega⟩) =
          w.val ⟨10 - r0 - 1 - 0, by omega⟩ + w.val ⟨10 - r0 - 1 - 1, by omega⟩ +
          w.val ⟨10 - r0 - 1 - 2, by omega⟩ := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
      linarith

/-- **6-Cell Size-3 Dichotomy** (used in `HalfA` Case 2a for `t1 ∈ {11, 12, 13, 14}`):
    For `15 ≤ n ≤ 18` and `n ≤ m`, letting `r_big = 19 - n` (`1 ≤ r_big ≤ 4`),
    either `w.val (n-4) + w.val (n-3) + w.val (n-2) + w.val (n-1) ≤ 1`,
    or `(2 ≤ r_big ∧ w.val (r_big-2) + w.val (r_big-1) ≤ 1)`,
    or `w.val (r_big-1) + w.val (n-2) + w.val (n-1) ≤ 1`. -/
lemma six_cell_size3_dichotomy {m : ℕ} (w : UnitWitness m 6)
    (n : ℕ) (hn15 : 15 ≤ n) (hn18 : n ≤ 18) (hnm : n ≤ m) :
    w.val ⟨n - 4, by omega⟩ + w.val ⟨n - 3, by omega⟩ + w.val ⟨n - 2, by omega⟩ + w.val ⟨n - 1, by omega⟩ ≤ 1 ∨
    (2 ≤ 19 - n ∧ w.val ⟨19 - n - 2, by omega⟩ + w.val ⟨19 - n - 1, by omega⟩ ≤ 1) ∨
    w.val ⟨19 - n - 1, by omega⟩ + w.val ⟨n - 2, by omega⟩ + w.val ⟨n - 1, by omega⟩ ≤ 1 := by
  let P : Finset (Fin m) := Finset.univ.filter (fun g : Fin m => g.val < n)
  have hP_card : P.card = n := by
    have hbij : P = (Finset.range n).attach.image (fun x =>
        ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
      ext g
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      exact ⟨fun hg => ⟨g.val, Finset.mem_range.mpr hg, rfl⟩,
        fun ⟨k, hk, heq⟩ => by rw [← heq]; exact Finset.mem_range.mp hk⟩
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => by
      apply Subtype.ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
  by_cases h4 : ∃ c : Fin 6, 4 ≤ (P ∩ w.cell c).card
  · left
    obtain ⟨c, hc⟩ := h4
    have hle := sum_ge_tail_of_card w (S := P ∩ w.cell c) (n := n) (k := 4) (by omega) hnm
      (fun g hg => (Finset.mem_filter.mp (Finset.mem_inter.mp hg).1).2) hc
    have hcell : bundleVal w.val (P ∩ w.cell c) ≤ 1 := by
      calc bundleVal w.val (P ∩ w.cell c) ≤ bundleVal w.val (w.cell c) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
        _ = 1 := w.cell_val c
    have hsum4 : (∑ i ∈ Finset.range 4, w.val ⟨n - 1 - i, by omega⟩) =
        w.val ⟨n - 4, by omega⟩ + w.val ⟨n - 3, by omega⟩ + w.val ⟨n - 2, by omega⟩ + w.val ⟨n - 1, by omega⟩ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      have h0 : (⟨n - 1 - 0, by omega⟩ : Fin m) = ⟨n - 1, by omega⟩ := Fin.ext (by try dsimp; try omega)
      have h1 : (⟨n - 1 - 1, by omega⟩ : Fin m) = ⟨n - 2, by omega⟩ := Fin.ext (by try dsimp; try omega)
      have h2 : (⟨n - 1 - 2, by omega⟩ : Fin m) = ⟨n - 3, by omega⟩ := Fin.ext (by try dsimp; try omega)
      have h3 : (⟨n - 1 - 3, by omega⟩ : Fin m) = ⟨n - 4, by omega⟩ := Fin.ext (by try dsimp; try omega)
      rw [h0, h1, h2, h3]; ring
    linarith
  · right
    push_neg at h4
    -- Every cell has `≤ 3` items of `P`, so at most `18 - n = r_big - 1` cells have `≤ 2` items!
    let Small := Finset.univ.filter (fun c : Fin 6 => (P ∩ w.cell c).card ≤ 2)
    have hsum_cells : ∑ c : Fin 6, (P ∩ w.cell c).card = n := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (w.cell_part.1 i j hij))]
      have hcov : Finset.univ.biUnion (fun c : Fin 6 => P ∩ w.cell c) = P := by
        ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        exact ⟨fun ⟨_, hg, _⟩ => hg, fun hg => ⟨w.cellOf g, hg, w.mem_cellOf g⟩⟩
      rw [hcov, hP_card]
    have hsum_ub : ∑ c : Fin 6, (P ∩ w.cell c).card ≤ 18 - Small.card := by
      have h1 : ∑ c : Fin 6, (P ∩ w.cell c).card =
          (∑ c ∈ Small, (P ∩ w.cell c).card) + (∑ c ∈ Finset.univ \ Small, (P ∩ w.cell c).card) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ Small)]; ring
      have hS1 : ∑ c ∈ Small, (P ∩ w.cell c).card ≤ 2 * Small.card := by
        calc ∑ c ∈ Small, (P ∩ w.cell c).card ≤ ∑ _c ∈ Small, 2 :=
              Finset.sum_le_sum (fun c hc => (Finset.mem_filter.mp hc).2)
          _ = 2 * Small.card := by simp [mul_comm]
      have hS2 : ∑ c ∈ Finset.univ \ Small, (P ∩ w.cell c).card ≤ 3 * (6 - Small.card) := by
        calc ∑ c ∈ Finset.univ \ Small, (P ∩ w.cell c).card
            ≤ ∑ _c ∈ Finset.univ \ Small, 3 := Finset.sum_le_sum (fun c _ => by have := h4 c; omega)
          _ = 3 * (Finset.univ \ Small).card := by simp [mul_comm]
          _ = 3 * (6 - Small.card) := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ Small), Finset.card_univ, Fintype.card_fin]
      have hScard : Small.card ≤ 6 := (Finset.card_le_univ Small).trans (by simp)
      omega
    have hSmall_le : Small.card ≤ 18 - n := by omega
    let Top : Finset (Fin m) := Finset.univ.filter (fun g : Fin m => g.val < 19 - n)
    have hTop_card : Top.card = 19 - n := by
      have hbij : Top = (Finset.range (19 - n)).attach.image (fun x =>
          ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
        ext g
        simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists]
        exact ⟨fun hg => ⟨g.val, Finset.mem_range.mpr hg, rfl⟩,
          fun ⟨k, hk, heq⟩ => by rw [← heq]; exact Finset.mem_range.mp hk⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => by
        apply Subtype.ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
    by_cases hcoll : ∃ x ∈ Top, ∃ y ∈ Top, x ≠ y ∧ w.cellOf x = w.cellOf y
    · left
      obtain ⟨x, hx, y, hy, hne, hcell⟩ := hcoll
      have hxlt : x.val < 19 - n := (Finset.mem_filter.mp hx).2
      have hylt : y.val < 19 - n := (Finset.mem_filter.mp hy).2
      have hge2 : 2 ≤ 19 - n := by
        have : x.val ≠ y.val := fun h => hne (Fin.ext h)
        omega
      refine ⟨hge2, ?_⟩
      have hpair := w.sum_pair_le_one_of_same_cell hne hcell
      by_cases hxy : x.val < y.val
      · have h1 : w.val ⟨19 - n - 2, by omega⟩ ≤ w.val x := w.antitone (Fin.mk_le_mk.mpr (by omega))
        have h2 : w.val ⟨19 - n - 1, by omega⟩ ≤ w.val y := w.antitone (Fin.mk_le_mk.mpr (by omega))
        linarith
      · have h1 : w.val ⟨19 - n - 2, by omega⟩ ≤ w.val y := w.antitone (Fin.mk_le_mk.mpr (by omega))
        have h2 : w.val ⟨19 - n - 1, by omega⟩ ≤ w.val x := w.antitone (Fin.mk_le_mk.mpr (by omega))
        linarith
    · right
      push_neg at hcoll
      -- `w.cellOf` is injective on `Top` (size `19 - n > Small.card`), so some `x ∈ Top` has `w.cellOf x ∉ Small`, i.e., `≥ 3` items!
      have hinj : Set.InjOn w.cellOf (Top : Set (Fin m)) := by
        intro x hx y hy hxy
        by_contra hne
        exact hcoll x hx y hy hne hxy
      have hex3 : ∃ x ∈ Top, 3 ≤ (P ∩ w.cell (w.cellOf x)).card := by
        by_contra hall
        push_neg at hall
        have hsub : Top.image w.cellOf ⊆ Small := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hall x hx; omega⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hinj, hTop_card] at this
        omega
      obtain ⟨x, hxTop, hx3⟩ := hex3
      have hxMem : x ∈ P ∩ w.cell (w.cellOf x) :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hxTop).2; omega⟩, w.mem_cellOf x⟩
      have hle := sum_ge_forced_tail_of_card w (S := P ∩ w.cell (w.cellOf x)) (n := n)
        (k := 3) (a := 19 - n - 1) (by omega) (by omega) hnm
        (fun g hg => (Finset.mem_filter.mp (Finset.mem_inter.mp hg).1).2) hx3 hxMem
        (by have := (Finset.mem_filter.mp hxTop).2; omega) (by omega)
      have hcell : bundleVal w.val (P ∩ w.cell (w.cellOf x)) ≤ 1 := by
        calc bundleVal w.val (P ∩ w.cell (w.cellOf x)) ≤ bundleVal w.val (w.cell (w.cellOf x)) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
          _ = 1 := w.cell_val (w.cellOf x)
      have hsum2 : (∑ i ∈ Finset.range (3 - 1), w.val ⟨n - 1 - i, by omega⟩) =
          w.val ⟨n - 2, by omega⟩ + w.val ⟨n - 1, by omega⟩ := by
        simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero]
        have h0 : (⟨n - 1 - 0, by omega⟩ : Fin m) = ⟨n - 1, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h1 : (⟨n - 1 - 1, by omega⟩ : Fin m) = ⟨n - 2, by omega⟩ := Fin.ext (by try dsimp; try omega)
        rw [h0, h1]; ring
      linarith

/-- Helper for `HalfA` Case 1 (`K0 = (), f = 2`): on `{0..13}` (`14 ≤ m`), either
    `v10 + v11 + v12 + v13 ≤ 1`, or `v8 + v9 + v10 + v11 + v12 + v13 ≤ 2` AND
    (`1 < v3 + v4 → v4 + v9 + v10 + v11 + v12 + v13 ≤ 2`). -/
lemma six_cell_14_case1 {m : ℕ} (hm : 14 ≤ m) (w : UnitWitness m 6) :
    w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ + w.val ⟨13, by omega⟩ ≤ 1 ∨
    (w.val ⟨8, by omega⟩ + w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ +
      w.val ⟨12, by omega⟩ + w.val ⟨13, by omega⟩ ≤ 2 ∧
     (1 < w.val ⟨3, by omega⟩ + w.val ⟨4, by omega⟩ →
      w.val ⟨4, by omega⟩ + w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ +
      w.val ⟨12, by omega⟩ + w.val ⟨13, by omega⟩ ≤ 2)) := by
  let P : Finset (Fin m) := Finset.univ.filter (fun g : Fin m => g.val < 14)
  have hP_card : P.card = 14 := by
    have hbij : P = (Finset.range 14).attach.image (fun x =>
        ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
      ext g
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      exact ⟨fun hg => ⟨g.val, Finset.mem_range.mpr hg, rfl⟩,
        fun ⟨k, hk, heq⟩ => by rw [← heq]; exact Finset.mem_range.mp hk⟩
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => by
      apply Subtype.ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
  by_cases h4 : ∃ c : Fin 6, 4 ≤ (P ∩ w.cell c).card
  · left
    obtain ⟨c, hc⟩ := h4
    have hle := sum_ge_tail_of_card w (S := P ∩ w.cell c) (n := 14) (k := 4) (by omega) hm
      (fun g hg => (Finset.mem_filter.mp (Finset.mem_inter.mp hg).1).2) hc
    have hcell : bundleVal w.val (P ∩ w.cell c) ≤ 1 := by
      calc bundleVal w.val (P ∩ w.cell c) ≤ bundleVal w.val (w.cell c) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
        _ = 1 := w.cell_val c
    have hsum4 : (∑ i ∈ Finset.range 4, w.val ⟨14 - 1 - i, by omega⟩) =
        w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ + w.val ⟨13, by omega⟩ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      have h0 : (⟨14 - 1 - 0, by omega⟩ : Fin m) = ⟨13, by omega⟩ := Fin.ext (by try dsimp; try omega)
      have h1 : (⟨14 - 1 - 1, by omega⟩ : Fin m) = ⟨12, by omega⟩ := Fin.ext (by try dsimp; try omega)
      have h2 : (⟨14 - 1 - 2, by omega⟩ : Fin m) = ⟨11, by omega⟩ := Fin.ext (by try dsimp; try omega)
      have h3 : (⟨14 - 1 - 3, by omega⟩ : Fin m) = ⟨10, by omega⟩ := Fin.ext (by try dsimp; try omega)
      rw [h0, h1, h2, h3]; ring
    linarith
  · right
    push_neg at h4
    -- Every cell has `≤ 3` items of `P`, so at least 2 distinct cells have `3` items of `P`.
    let Big := Finset.univ.filter (fun c : Fin 6 => 3 ≤ (P ∩ w.cell c).card)
    have hsum_cells : ∑ c : Fin 6, (P ∩ w.cell c).card = 14 := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (w.cell_part.1 i j hij))]
      have hcov : Finset.univ.biUnion (fun c : Fin 6 => P ∩ w.cell c) = P := by
        ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        exact ⟨fun ⟨_, hg, _⟩ => hg, fun hg => ⟨w.cellOf g, hg, w.mem_cellOf g⟩⟩
      rw [hcov, hP_card]
    have hBig_ge2 : 2 ≤ Big.card := by
      by_contra hlt
      push_neg at hlt
      have h1 : ∑ c : Fin 6, (P ∩ w.cell c).card =
          (∑ c ∈ Big, (P ∩ w.cell c).card) + (∑ c ∈ Finset.univ \ Big, (P ∩ w.cell c).card) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ Big)]; ring
      have hB1 : ∑ c ∈ Big, (P ∩ w.cell c).card ≤ 3 * Big.card := by
        calc ∑ c ∈ Big, (P ∩ w.cell c).card ≤ ∑ _c ∈ Big, 3 :=
              Finset.sum_le_sum (fun c _ => by have := h4 c; omega)
          _ = 3 * Big.card := by simp [mul_comm]
      have hB2 : ∑ c ∈ Finset.univ \ Big, (P ∩ w.cell c).card ≤ 2 * (6 - Big.card) := by
        calc ∑ c ∈ Finset.univ \ Big, (P ∩ w.cell c).card
            ≤ ∑ _c ∈ Finset.univ \ Big, 2 := Finset.sum_le_sum (fun c hc => by
                have hnot : c ∉ Big := (Finset.mem_sdiff.mp hc).2
                simp only [Big, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; omega)
          _ = 2 * (Finset.univ \ Big).card := by simp [mul_comm]
          _ = 2 * (6 - Big.card) := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ Big), Finset.card_univ, Fintype.card_fin]
      have hBcard : Big.card ≤ 6 := (Finset.card_le_univ Big).trans (by simp)
      omega
    obtain ⟨c1, hc1, c2, hc2, hc12⟩ := Finset.one_lt_card.mp (by omega : 1 < Big.card)
    let U := (P ∩ w.cell c1) ∪ (P ∩ w.cell c2)
    have hdisj : Disjoint (P ∩ w.cell c1) (P ∩ w.cell c2) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (w.cell_part.1 c1 c2 hc12)
    have hU_card : 6 ≤ U.card := by
      rw [Finset.card_union_of_disjoint hdisj]
      have h1 := (Finset.mem_filter.mp hc1).2
      have h2 := (Finset.mem_filter.mp hc2).2
      omega
    have hU_val : bundleVal w.val U ≤ 2 := by
      unfold bundleVal
      rw [Finset.sum_union hdisj]
      have h1 : ∑ g ∈ P ∩ w.cell c1, w.val g ≤ 1 := by
        calc ∑ g ∈ P ∩ w.cell c1, w.val g ≤ ∑ g ∈ w.cell c1, w.val g :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
          _ = 1 := w.cell_val c1
      have h2 : ∑ g ∈ P ∩ w.cell c2, w.val g ≤ 1 := by
        calc ∑ g ∈ P ∩ w.cell c2, w.val g ≤ ∑ g ∈ w.cell c2, w.val g :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
          _ = 1 := w.cell_val c2
      linarith
    have hU_lt : ∀ g ∈ U, g.val < 14 := by
      intro g hg
      rcases Finset.mem_union.mp hg with h | h
      · exact (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2
      · exact (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2
    constructor
    · have hle := sum_ge_tail_of_card w (S := U) (n := 14) (k := 6) (by omega) hm hU_lt hU_card
      have hsum6 : (∑ i ∈ Finset.range 6, w.val ⟨14 - 1 - i, by omega⟩) =
          w.val ⟨8, by omega⟩ + w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ +
          w.val ⟨12, by omega⟩ + w.val ⟨13, by omega⟩ := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        have h0 : (⟨14 - 1 - 0, by omega⟩ : Fin m) = ⟨13, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h1 : (⟨14 - 1 - 1, by omega⟩ : Fin m) = ⟨12, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h2 : (⟨14 - 1 - 2, by omega⟩ : Fin m) = ⟨11, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h3 : (⟨14 - 1 - 3, by omega⟩ : Fin m) = ⟨10, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h4 : (⟨14 - 1 - 4, by omega⟩ : Fin m) = ⟨9, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h5 : (⟨14 - 1 - 5, by omega⟩ : Fin m) = ⟨8, by omega⟩ := Fin.ext (by try dsimp; try omega)
        rw [h0, h1, h2, h3, h4, h5]; ring
      linarith
    · intro h34
      -- `{0,1,2,3,4}` are in 5 distinct cells, so at least one of `c1, c2` contains an item `≤ 4`!
      let H := Finset.univ.filter (fun g : Fin m => g.val < 5)
      have hH_card : H.card = 5 := by
        have hbij : H = (Finset.range 5).attach.image (fun x =>
            ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext g
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists]
          exact ⟨fun hg => ⟨g.val, Finset.mem_range.mpr hg, rfl⟩,
            fun ⟨k, hk, heq⟩ => by rw [← heq]; exact Finset.mem_range.mp hk⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => by
          apply Subtype.ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
      have hinj : Set.InjOn w.cellOf (H : Set (Fin m)) := by
        intro x hx y hy hxy
        by_contra hne
        have hpair := w.sum_pair_le_one_of_same_cell hne hxy
        have hxlt := (Finset.mem_filter.mp hx).2
        have hylt := (Finset.mem_filter.mp hy).2
        by_cases hlt : x.val < y.val
        · have h1 : w.val ⟨3, by omega⟩ ≤ w.val x := w.antitone (Fin.mk_le_mk.mpr (by omega))
          have h2 : w.val ⟨4, by omega⟩ ≤ w.val y := w.antitone (Fin.mk_le_mk.mpr (by omega))
          linarith
        · have h1 : w.val ⟨3, by omega⟩ ≤ w.val y := w.antitone (Fin.mk_le_mk.mpr (by omega))
          have h2 : w.val ⟨4, by omega⟩ ≤ w.val x := w.antitone (Fin.mk_le_mk.mpr (by omega))
          linarith
      have hC5_card : (H.image w.cellOf).card = 5 := by rw [Finset.card_image_of_injOn hinj, hH_card]
      have hex_in_U : ∃ x ∈ U, x.val ≤ 4 := by
        have hmem_one : c1 ∈ H.image w.cellOf ∨ c2 ∈ H.image w.cellOf := by
          by_contra hneither
          push_neg at hneither
          have hsub : H.image w.cellOf ⊆ (Finset.univ.erase c1).erase c2 := by
            intro c hc
            rw [Finset.mem_erase, Finset.mem_erase]
            exact ⟨fun h => hneither.2 (h ▸ hc), fun h => hneither.1 (h ▸ hc), Finset.mem_univ c⟩
          have hle := Finset.card_le_card hsub
          rw [hC5_card, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_univ c2⟩),
            Finset.card_erase_of_mem (Finset.mem_univ c1), Finset.card_univ, Fintype.card_fin] at hle
          omega
        rcases hmem_one with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨x, hxH, hxc⟩
          have hxlt := (Finset.mem_filter.mp hxH).2
          exact ⟨x, Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hxc ▸ w.mem_cellOf x⟩), by omega⟩
        · rcases Finset.mem_image.mp h2 with ⟨x, hxH, hxc⟩
          have hxlt := (Finset.mem_filter.mp hxH).2
          exact ⟨x, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hxc ▸ w.mem_cellOf x⟩), by omega⟩
      obtain ⟨x, hxU, hx4⟩ := hex_in_U
      have hle := sum_ge_forced_tail_of_card w (S := U) (n := 14) (k := 6) (a := 4)
        (by omega) (by omega) hm hU_lt hU_card hxU hx4 (by omega)
      have hsum5 : (∑ i ∈ Finset.range (6 - 1), w.val ⟨14 - 1 - i, by omega⟩) =
          w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ +
          w.val ⟨12, by omega⟩ + w.val ⟨13, by omega⟩ := by
        simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero]
        have h0 : (⟨14 - 1 - 0, by omega⟩ : Fin m) = ⟨13, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h1 : (⟨14 - 1 - 1, by omega⟩ : Fin m) = ⟨12, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h2 : (⟨14 - 1 - 2, by omega⟩ : Fin m) = ⟨11, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h3 : (⟨14 - 1 - 3, by omega⟩ : Fin m) = ⟨10, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h4 : (⟨14 - 1 - 4, by omega⟩ : Fin m) = ⟨9, by omega⟩ := Fin.ext (by try dsimp; try omega)
        rw [h0, h1, h2, h3, h4]; ring
      linarith

/-- Helper for `HalfA` Case 1 (`K0 = (0,), f = 1`): on `{0..12}` (`13 ≤ m`), one of 4 bounds holds. -/
lemma six_cell_13_case1 {m : ℕ} (hm : 13 ≤ m) (w : UnitWitness m 6) :
    w.val ⟨0, by omega⟩ + w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ ≤ 1 ∨
    w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ ≤ 1 ∨
    w.val ⟨0, by omega⟩ + w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ ≤ 2 ∨
    (w.val ⟨7, by omega⟩ + w.val ⟨8, by omega⟩ + w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ +
      w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ ≤ 2 ∧
     (1 < w.val ⟨3, by omega⟩ + w.val ⟨4, by omega⟩ →
      w.val ⟨4, by omega⟩ + w.val ⟨8, by omega⟩ + w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ +
      w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ ≤ 2)) := by
  let P : Finset (Fin m) := Finset.univ.filter (fun g : Fin m => g.val < 13)
  have hP_card : P.card = 13 := by
    have hbij : P = (Finset.range 13).attach.image (fun x =>
        ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
      ext g
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      exact ⟨fun hg => ⟨g.val, Finset.mem_range.mpr hg, rfl⟩,
        fun ⟨k, hk, heq⟩ => by rw [← heq]; exact Finset.mem_range.mp hk⟩
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => by
      apply Subtype.ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
  let g0 : Fin m := ⟨0, by omega⟩
  let c0 : Fin 6 := w.cellOf g0
  have hg0P : g0 ∈ P ∩ w.cell c0 :=
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [g0]; omega⟩, w.mem_cellOf g0⟩
  -- Branch 1: `|P ∩ cell c0| ≥ 3`
  by_cases hc0_3 : 3 ≤ (P ∩ w.cell c0).card
  · left
    have hle := sum_ge_forced_tail_of_card w (S := P ∩ w.cell c0) (n := 13) (k := 3) (a := 0)
      (by omega) (by omega) hm
      (fun g hg => (Finset.mem_filter.mp (Finset.mem_inter.mp hg).1).2) hc0_3 hg0P le_rfl (by omega)
    have hcell : bundleVal w.val (P ∩ w.cell c0) ≤ 1 := by
      calc bundleVal w.val (P ∩ w.cell c0) ≤ bundleVal w.val (w.cell c0) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
        _ = 1 := w.cell_val c0
    have hsum2 : (∑ i ∈ Finset.range (3 - 1), w.val ⟨13 - 1 - i, by omega⟩) =
        w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ := by
      simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero]
      have h0 : (⟨13 - 1 - 0, by omega⟩ : Fin m) = ⟨12, by omega⟩ := Fin.ext (by try dsimp; try omega)
      have h1 : (⟨13 - 1 - 1, by omega⟩ : Fin m) = ⟨11, by omega⟩ := Fin.ext (by try dsimp; try omega)
      rw [h0, h1]; ring
    linarith
  -- Branch 2: some cell has `≥ 4` items of `P`
  by_cases h4 : ∃ c : Fin 6, 4 ≤ (P ∩ w.cell c).card
  · right; left
    obtain ⟨c, hc⟩ := h4
    have hle := sum_ge_tail_of_card w (S := P ∩ w.cell c) (n := 13) (k := 4) (by omega) hm
      (fun g hg => (Finset.mem_filter.mp (Finset.mem_inter.mp hg).1).2) hc
    have hcell : bundleVal w.val (P ∩ w.cell c) ≤ 1 := by
      calc bundleVal w.val (P ∩ w.cell c) ≤ bundleVal w.val (w.cell c) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
        _ = 1 := w.cell_val c
    have hsum4 : (∑ i ∈ Finset.range 4, w.val ⟨13 - 1 - i, by omega⟩) =
        w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      have h0 : (⟨13 - 1 - 0, by omega⟩ : Fin m) = ⟨12, by omega⟩ := Fin.ext (by try dsimp; try omega)
      have h1 : (⟨13 - 1 - 1, by omega⟩ : Fin m) = ⟨11, by omega⟩ := Fin.ext (by try dsimp; try omega)
      have h2 : (⟨13 - 1 - 2, by omega⟩ : Fin m) = ⟨10, by omega⟩ := Fin.ext (by try dsimp; try omega)
      have h3 : (⟨13 - 1 - 3, by omega⟩ : Fin m) = ⟨9, by omega⟩ := Fin.ext (by try dsimp; try omega)
      rw [h0, h1, h2, h3]; ring
    linarith
  push_neg at hc0_3 h4
  have hsum_cells : ∑ c : Fin 6, (P ∩ w.cell c).card = 13 := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (w.cell_part.1 i j hij))]
    have hcov : Finset.univ.biUnion (fun c : Fin 6 => P ∩ w.cell c) = P := by
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      exact ⟨fun ⟨_, hg, _⟩ => hg, fun hg => ⟨w.cellOf g, hg, w.mem_cellOf g⟩⟩
    rw [hcov, hP_card]
  have hsum_other : ∑ c ∈ Finset.univ.erase c0, (P ∩ w.cell c).card = 13 - (P ∩ w.cell c0).card := by
    have h1 := Finset.add_sum_erase Finset.univ (fun c : Fin 6 => (P ∩ w.cell c).card) (Finset.mem_univ c0)
    omega
  -- Branch 3: `|P ∩ cell c0| = 2`, so some `c* ≠ c0` has `3` items of `P`, giving `|c0 ∪ c*| = 5`!
  by_cases hc0_2 : (P ∩ w.cell c0).card = 2
  · right; right; left
    have hex3 : ∃ c ∈ Finset.univ.erase c0, 3 ≤ (P ∩ w.cell c).card := by
      by_contra hall
      push_neg at hall
      have hle : ∑ c ∈ Finset.univ.erase c0, (P ∩ w.cell c).card ≤ 10 := by
        calc ∑ c ∈ Finset.univ.erase c0, (P ∩ w.cell c).card ≤ ∑ _c ∈ Finset.univ.erase c0, 2 :=
              Finset.sum_le_sum (fun c hc => by have := hall c hc; omega)
          _ = 10 := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin]; decide
      omega
    obtain ⟨cStar, hcStar_mem, hcStar3⟩ := hex3
    have hcne : c0 ≠ cStar := (Finset.mem_erase.mp hcStar_mem).1.symm
    let U := (P ∩ w.cell c0) ∪ (P ∩ w.cell cStar)
    have hdisj : Disjoint (P ∩ w.cell c0) (P ∩ w.cell cStar) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (w.cell_part.1 c0 cStar hcne)
    have hU_card : 5 ≤ U.card := by rw [Finset.card_union_of_disjoint hdisj]; omega
    have hU_val : bundleVal w.val U ≤ 2 := by
      unfold bundleVal
      rw [Finset.sum_union hdisj]
      have h1 : ∑ g ∈ P ∩ w.cell c0, w.val g ≤ 1 := by
        calc ∑ g ∈ P ∩ w.cell c0, w.val g ≤ ∑ g ∈ w.cell c0, w.val g :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
          _ = 1 := w.cell_val c0
      have h2 : ∑ g ∈ P ∩ w.cell cStar, w.val g ≤ 1 := by
        calc ∑ g ∈ P ∩ w.cell cStar, w.val g ≤ ∑ g ∈ w.cell cStar, w.val g :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
          _ = 1 := w.cell_val cStar
      linarith
    have hU_lt : ∀ g ∈ U, g.val < 13 := by
      intro g hg
      rcases Finset.mem_union.mp hg with h | h
      · exact (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2
      · exact (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2
    have hle := sum_ge_forced_tail_of_card w (S := U) (n := 13) (k := 5) (a := 0)
      (by omega) (by omega) hm hU_lt hU_card (Finset.mem_union_left _ hg0P) le_rfl (by omega)
    have hsum4 : (∑ i ∈ Finset.range (5 - 1), w.val ⟨13 - 1 - i, by omega⟩) =
        w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ + w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ := by
      simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero]
      have h0 : (⟨13 - 1 - 0, by omega⟩ : Fin m) = ⟨12, by omega⟩ := Fin.ext (by try dsimp; try omega)
      have h1 : (⟨13 - 1 - 1, by omega⟩ : Fin m) = ⟨11, by omega⟩ := Fin.ext (by try dsimp; try omega)
      have h2 : (⟨13 - 1 - 2, by omega⟩ : Fin m) = ⟨10, by omega⟩ := Fin.ext (by try dsimp; try omega)
      have h3 : (⟨13 - 1 - 3, by omega⟩ : Fin m) = ⟨9, by omega⟩ := Fin.ext (by try dsimp; try omega)
      rw [h0, h1, h2, h3]; ring
    linarith
  -- Branch 4: `|P ∩ cell c0| = 1`, so `12` items `{1..12}` are in the 5 cells `Finset.univ.erase c0`!
  · right; right; right
    have hc0_1 : (P ∩ w.cell c0).card = 1 := by
      have hpos : 1 ≤ (P ∩ w.cell c0).card := Finset.card_pos.mpr ⟨g0, hg0P⟩
      omega
    let Others := Finset.univ.erase c0
    let Big := Others.filter (fun c => 3 ≤ (P ∩ w.cell c).card)
    have hBig_ge2 : 2 ≤ Big.card := by
      by_contra hlt
      push_neg at hlt
      have h1 : ∑ c ∈ Others, (P ∩ w.cell c).card =
          (∑ c ∈ Big, (P ∩ w.cell c).card) + (∑ c ∈ Others \ Big, (P ∩ w.cell c).card) := by
        have hsub : Big ⊆ Others := Finset.filter_subset _ _
        rw [← Finset.sum_sdiff hsub]; ring
      have hB1 : ∑ c ∈ Big, (P ∩ w.cell c).card ≤ 3 * Big.card := by
        calc ∑ c ∈ Big, (P ∩ w.cell c).card ≤ ∑ _c ∈ Big, 3 :=
              Finset.sum_le_sum (fun c _ => by have := h4 c; omega)
          _ = 3 * Big.card := by simp [mul_comm]
      have hO_card : Others.card = 5 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin]
      have hB2 : ∑ c ∈ Others \ Big, (P ∩ w.cell c).card ≤ 2 * (5 - Big.card) := by
        calc ∑ c ∈ Others \ Big, (P ∩ w.cell c).card
            ≤ ∑ _c ∈ Others \ Big, 2 := Finset.sum_le_sum (fun c hc => by
                have hnot : c ∉ Big := (Finset.mem_sdiff.mp hc).2
                have hcO : c ∈ Others := (Finset.mem_sdiff.mp hc).1
                simp only [Big, Finset.mem_filter, not_and, not_le] at hnot
                have := hnot hcO; omega)
          _ = 2 * (Others \ Big).card := by simp [mul_comm]
          _ = 2 * (5 - Big.card) := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hO_card]
      change ∑ c ∈ Others, (P ∩ w.cell c).card = 13 - (P ∩ w.cell c0).card at hsum_other
      omega
    obtain ⟨c1, hc1, c2, hc2, hc12⟩ := Finset.one_lt_card.mp (by omega : 1 < Big.card)
    let U := (P ∩ w.cell c1) ∪ (P ∩ w.cell c2)
    have hdisj : Disjoint (P ∩ w.cell c1) (P ∩ w.cell c2) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (w.cell_part.1 c1 c2 hc12)
    have hU_card : 6 ≤ U.card := by
      rw [Finset.card_union_of_disjoint hdisj]
      have h1 := (Finset.mem_filter.mp hc1).2
      have h2 := (Finset.mem_filter.mp hc2).2
      omega
    have hU_val : bundleVal w.val U ≤ 2 := by
      unfold bundleVal
      rw [Finset.sum_union hdisj]
      have h1 : ∑ g ∈ P ∩ w.cell c1, w.val g ≤ 1 := by
        calc ∑ g ∈ P ∩ w.cell c1, w.val g ≤ ∑ g ∈ w.cell c1, w.val g :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
          _ = 1 := w.cell_val c1
      have h2 : ∑ g ∈ P ∩ w.cell c2, w.val g ≤ 1 := by
        calc ∑ g ∈ P ∩ w.cell c2, w.val g ≤ ∑ g ∈ w.cell c2, w.val g :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun g _ _ => w.nonneg g)
          _ = 1 := w.cell_val c2
      linarith
    have hU_lt : ∀ g ∈ U, g.val < 13 := by
      intro g hg
      rcases Finset.mem_union.mp hg with h | h
      · exact (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2
      · exact (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2
    constructor
    · have hle := sum_ge_tail_of_card w (S := U) (n := 13) (k := 6) (by omega) hm hU_lt hU_card
      have hsum6 : (∑ i ∈ Finset.range 6, w.val ⟨13 - 1 - i, by omega⟩) =
          w.val ⟨7, by omega⟩ + w.val ⟨8, by omega⟩ + w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ +
          w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        have h0 : (⟨13 - 1 - 0, by omega⟩ : Fin m) = ⟨12, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h1 : (⟨13 - 1 - 1, by omega⟩ : Fin m) = ⟨11, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h2 : (⟨13 - 1 - 2, by omega⟩ : Fin m) = ⟨10, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h3 : (⟨13 - 1 - 3, by omega⟩ : Fin m) = ⟨9, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h4 : (⟨13 - 1 - 4, by omega⟩ : Fin m) = ⟨8, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h5 : (⟨13 - 1 - 5, by omega⟩ : Fin m) = ⟨7, by omega⟩ := Fin.ext (by try dsimp; try omega)
        rw [h0, h1, h2, h3, h4, h5]; ring
      linarith
    · intro h34
      -- `{1, 2, 3, 4}` are in `4` distinct cells of `Others` (since `P ∩ cell c0 = {g0}`!),
      -- so at least one of `c1, c2 ∈ Others` contains an item of `{1, 2, 3, 4}`!
      let H := Finset.univ.filter (fun g : Fin m => 1 ≤ g.val ∧ g.val < 5)
      have hH_card : H.card = 4 := by
        have hbij : H = (Finset.Ico 1 5).attach.image (fun x =>
            ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩) := by
          ext g
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
          exact ⟨fun hg => ⟨g.val, hg, rfl⟩, fun ⟨k, hk, heq⟩ => by rw [← heq]; exact hk⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => by
          apply Subtype.ext; exact congrArg Fin.val h), Finset.card_attach, Nat.card_Ico]
      have hinj : Set.InjOn w.cellOf (H : Set (Fin m)) := by
        intro x hx y hy hxy
        by_contra hne
        have hpair := w.sum_pair_le_one_of_same_cell hne hxy
        have hxlt := (Finset.mem_filter.mp hx).2.2
        have hylt := (Finset.mem_filter.mp hy).2.2
        by_cases hlt : x.val < y.val
        · have h1 : w.val ⟨3, by omega⟩ ≤ w.val x := w.antitone (Fin.mk_le_mk.mpr (by omega))
          have h2 : w.val ⟨4, by omega⟩ ≤ w.val y := w.antitone (Fin.mk_le_mk.mpr (by omega))
          linarith
        · have h1 : w.val ⟨3, by omega⟩ ≤ w.val y := w.antitone (Fin.mk_le_mk.mpr (by omega))
          have h2 : w.val ⟨4, by omega⟩ ≤ w.val x := w.antitone (Fin.mk_le_mk.mpr (by omega))
          linarith
      have hH_sub_O : H.image w.cellOf ⊆ Others := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨x, hxH, rfl⟩
        rw [Finset.mem_erase]
        refine ⟨fun heq => ?_, Finset.mem_univ _⟩
        have hxP : x ∈ P ∩ w.cell c0 :=
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hxH).2.2; omega⟩, heq ▸ w.mem_cellOf x⟩
        have hxne : x ≠ g0 := fun h => by
          have := (Finset.mem_filter.mp hxH).2.1
          have : x.val = 0 := congrArg Fin.val h
          omega
        have h2 : 2 ≤ (P ∩ w.cell c0).card := by
          calc 2 = ({x, g0} : Finset (Fin m)).card := (Finset.card_pair hxne).symm
            _ ≤ (P ∩ w.cell c0).card := Finset.card_le_card (by
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz
                · exact hxP
                · rw [Finset.mem_singleton.mp hz]; exact hg0P)
        omega
      have hC4_card : (H.image w.cellOf).card = 4 := by rw [Finset.card_image_of_injOn hinj, hH_card]
      have hex_in_U : ∃ x ∈ U, x.val ≤ 4 := by
        have hmem_one : c1 ∈ H.image w.cellOf ∨ c2 ∈ H.image w.cellOf := by
          by_contra hneither
          push_neg at hneither
          have hc1O : c1 ∈ Others := (Finset.mem_filter.mp hc1).1
          have hc2O : c2 ∈ Others := (Finset.mem_filter.mp hc2).1
          have hsub : H.image w.cellOf ⊆ (Others.erase c1).erase c2 := by
            intro c hc
            rw [Finset.mem_erase, Finset.mem_erase]
            exact ⟨fun h => hneither.2 (h ▸ hc), fun h => hneither.1 (h ▸ hc), hH_sub_O hc⟩
          have hle := Finset.card_le_card hsub
          have hO_card : Others.card = 5 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin]
          rw [hC4_card, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc12.symm, hc2O⟩),
            Finset.card_erase_of_mem hc1O, hO_card] at hle
          omega
        rcases hmem_one with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨x, hxH, hxc⟩
          have hxlt := (Finset.mem_filter.mp hxH).2.2
          exact ⟨x, Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hxc ▸ w.mem_cellOf x⟩), by omega⟩
        · rcases Finset.mem_image.mp h2 with ⟨x, hxH, hxc⟩
          have hxlt := (Finset.mem_filter.mp hxH).2.2
          exact ⟨x, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hxc ▸ w.mem_cellOf x⟩), by omega⟩
      obtain ⟨x, hxU, hx4⟩ := hex_in_U
      have hle := sum_ge_forced_tail_of_card w (S := U) (n := 13) (k := 6) (a := 4)
        (by omega) (by omega) hm hU_lt hU_card hxU hx4 (by omega)
      have hsum5 : (∑ i ∈ Finset.range (6 - 1), w.val ⟨13 - 1 - i, by omega⟩) =
          w.val ⟨8, by omega⟩ + w.val ⟨9, by omega⟩ + w.val ⟨10, by omega⟩ +
          w.val ⟨11, by omega⟩ + w.val ⟨12, by omega⟩ := by
        simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero]
        have h0 : (⟨13 - 1 - 0, by omega⟩ : Fin m) = ⟨12, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h1 : (⟨13 - 1 - 1, by omega⟩ : Fin m) = ⟨11, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h2 : (⟨13 - 1 - 2, by omega⟩ : Fin m) = ⟨10, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h3 : (⟨13 - 1 - 3, by omega⟩ : Fin m) = ⟨9, by omega⟩ := Fin.ext (by try dsimp; try omega)
        have h4 : (⟨13 - 1 - 4, by omega⟩ : Fin m) = ⟨8, by omega⟩ := Fin.ext (by try dsimp; try omega)
        rw [h0, h1, h2, h3, h4]; ring
      linarith

/-! ## Helper: Extracting Sorted Distinct Triggers from `lptRun` -/

/-- If `F` is a `Finset (Fin k)` of newly filled bundles under `lptRun`, each has a distinct
    trigger `t r` (`start ≤ t r < m`) with `bundleVal v (B_m r) < 1 + v (t r)`. -/
lemma lptRun_triggers_bound {m k : ℕ} (hk : 0 < k) (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g)
    (init : Fin k → Finset (Fin m)) (start : ℕ) (hstart : start ≤ m)
    (u : Fin k) (hu : bundleVal v (lptRun hk v init start m le_rfl u) < 1)
    (F : Finset (Fin k))
    (hF_init : ∀ r ∈ F, bundleVal v (init r) < 1)
    (hF_end : ∀ r ∈ F, 1 ≤ bundleVal v (lptRun hk v init start m le_rfl r)) :
    ∃ (trig : Fin k → ℕ),
      (∀ r ∈ F, start ≤ trig r ∧ trig r < m) ∧
      Set.InjOn trig (F : Set (Fin k)) ∧
      (∀ r ∈ F, ∀ (hr : trig r < m),
        bundleVal v (lptRun hk v init start m le_rfl r) < 1 + v ⟨trig r, hr⟩) ∧
      (∀ r ∈ F, ∀ (hr : trig r < m),
        lptChoice hk v init start (trig r) hr = r ∧
        bundleVal v (lptRun hk v init start (trig r) (Nat.le_of_lt hr) r) < 1 ∧
        1 ≤ bundleVal v (lptRun hk v init start (trig r + 1) hr r) ∧
        lptRun hk v init start m le_rfl r = lptRun hk v init start (trig r + 1) hr r) := by
  have hex : ∀ r ∈ F, ∃ (t : ℕ) (ht : t < m), start ≤ t ∧
      lptChoice hk v init start t ht = r ∧
      bundleVal v (lptRun hk v init start t (Nat.le_of_lt ht) r) < 1 ∧
      1 ≤ bundleVal v (lptRun hk v init start (t + 1) ht r) ∧
      lptRun hk v init start m le_rfl r = lptRun hk v init start (t + 1) ht r :=
    fun r hr => lptRun_exists_trigger hk v hv init start hstart u hu r (hF_init r hr) (hF_end r hr)
  let trig : Fin k → ℕ := fun r => if h : r ∈ F then (hex r h).choose else 0
  refine ⟨trig, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hspec := (hex r hr).choose_spec
    simp only [trig, dif_pos hr]
    exact ⟨hspec.choose_spec.1, hspec.choose⟩
  · intro r1 hr1 r2 hr2 heq
    rw [Finset.mem_coe] at hr1 hr2
    dsimp only [trig] at heq
    rw [dif_pos hr1, dif_pos hr2] at heq
    have hs1 := (hex r1 hr1).choose_spec
    have hs2 := (hex r2 hr2).choose_spec
    have hlt1 : (hex r1 hr1).choose < m := hs1.choose
    have hlt2 : (hex r2 hr2).choose < m := hs2.choose
    have hc1 : lptChoice hk v init start (hex r1 hr1).choose hlt1 = r1 := hs1.choose_spec.2.1
    have hc2 : lptChoice hk v init start (hex r2 hr2).choose hlt2 = r2 := hs2.choose_spec.2.1
    generalize (hex r1 hr1).choose = t1 at heq hlt1 hc1
    generalize (hex r2 hr2).choose = t2 at heq hlt2 hc2
    subst heq
    rw [← hc1, ← hc2]
  · intro r hr htr
    have hspec := (hex r hr).choose_spec
    have hteq : trig r = (hex r hr).choose := dif_pos hr
    have hst : start ≤ trig r := hteq ▸ hspec.choose_spec.1
    have h3 : lptChoice hk v init start (trig r) htr = r ∧
        bundleVal v (lptRun hk v init start (trig r) (Nat.le_of_lt htr) r) < 1 ∧
        lptRun hk v init start m le_rfl r = lptRun hk v init start (trig r + 1) htr r := by
      revert htr; rw [hteq]; intro htr
      exact ⟨hspec.choose_spec.2.1, hspec.choose_spec.2.2.1, hspec.choose_spec.2.2.2.2⟩
    obtain ⟨hch, hlt1, hfinal⟩ := h3
    rw [hfinal, lptRun_succ_ge hk v init start (trig r) hst htr, hch, Function.update_self]
    have hle : bundleVal v (insert ⟨trig r, htr⟩ (lptRun hk v init start (trig r) (Nat.le_of_lt htr) r)) ≤
        v ⟨trig r, htr⟩ + bundleVal v (lptRun hk v init start (trig r) (Nat.le_of_lt htr) r) := by
      unfold bundleVal
      by_cases hmem : ⟨trig r, htr⟩ ∈ lptRun hk v init start (trig r) (Nat.le_of_lt htr) r
      · rw [Finset.insert_eq_of_mem hmem]; linarith [hv ⟨trig r, htr⟩]
      · rw [Finset.sum_insert hmem]
    linarith
  · intro r hr htr
    have hspec := (hex r hr).choose_spec
    have hteq : trig r = (hex r hr).choose := dif_pos hr
    revert htr; rw [hteq]; intro htr
    exact hspec.choose_spec.2

end OrdinalMMS5
