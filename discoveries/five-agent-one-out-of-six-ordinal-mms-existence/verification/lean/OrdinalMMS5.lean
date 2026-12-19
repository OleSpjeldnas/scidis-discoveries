import OrdinalMMS5.Defs
import OrdinalMMS5.Matching
import OrdinalMMS5.BaseCases
import OrdinalMMS5.HalfB
import OrdinalMMS5.HalfA

/-!
# 1-out-of-6 Maximin-Share Allocations for Five Agents

This root module assembles the complete proof of the headline theorem:
for every finite set `M` of indivisible goods and every profile of nonnegative additive
valuations `v : Fin 5 → M → ℝ`, there exists a complete 5-partition `A : Fin 5 → Finset M`
giving every agent at least their 1-out-of-6 maximin share.
-/

namespace OrdinalMMS5

open Classical

/-- Unified 5-agent assembly from a divider partition `B` satisfying Half A and a Half B oracle
    for every non-divider agent on any bundle of `B` that they value `< 1`. -/
private theorem assemble_five_agents {m : ℕ} (hm : 12 ≤ m)
    (w : Fin 5 → UnitWitness m 6)
    (hR1 : ∀ a : Fin 5, (w a).val ⟨0, by omega⟩ < 1)
    (hR2 : ∀ a : Fin 5, (w a).val ⟨5, by omega⟩ + (w a).val ⟨6, by omega⟩ < 1)
    (div : Fin 5)
    (B : Fin 5 → Finset (Fin m))
    (hBpart : IsPartition 5 B)
    (hBdiv : ∀ j : Fin 5, 1 ≤ bundleVal (w div).val (B j))
    (hBH1 : ∀ j : Fin 5, B j ∩ H1 m = {⟨j.val, by omega⟩})
    (hHalfB : ∀ (a : Fin 5) (j : Fin 5),
      bundleVal (w a).val (B j) < 1 →
      ∃ B4 : Fin 4 → Finset (Fin m),
        (∀ k l : Fin 4, k ≠ l → Disjoint (B4 k) (B4 l)) ∧
        Finset.univ.biUnion B4 = Finset.univ \ B j ∧
        (∀ k : Fin 4, (B4 k ∩ (H1 m \ {⟨j.val, by omega⟩})).card = 1) ∧
        (∀ k : Fin 4, 1 ≤ bundleVal (w a).val (B4 k))) :
    ∃ A : Fin 5 → Finset (Fin m), IsPartition 5 A ∧
      ∀ i : Fin 5, 1 ≤ bundleVal (w i).val (A i) := by
  -- Helper: total value of all goods is 6 for every agent
  have htot6 : ∀ a : Fin 5, ∑ g : Fin m, (w a).val g = 6 :=
    fun a => unitWitness_sum_univ_eq_six (w a)
  -- Helper: H1 m has cardinality 5
  have hH1_card : (H1 m).card = 5 := by
    have hbij : H1 m = (Finset.range 5).attach.image (fun x =>
        ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
      ext g
      simp only [H1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      exact ⟨fun hg => ⟨g.val, Finset.mem_range.mpr hg, rfl⟩,
        fun ⟨k, hk, heq⟩ => by rw [← heq]; exact Finset.mem_range.mp hk⟩
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => by
      apply Subtype.ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
  -- Step 1: Envy-free matching of agents to the 5 bundles of B
  let acc1 : Fin 5 → Fin 5 → Prop := fun a j => 1 ≤ bundleVal (w a).val (B j)
  obtain ⟨S, f, _, hdivS, hf_inj, hf_acc, hno_envy⟩ :=
    envy_free_matching (Finset.univ : Finset (Fin 5)) (Finset.univ : Finset (Fin 5)) acc1
      div (Finset.mem_univ div) (fun j _ => hBdiv j) le_rfl
  let U : Finset (Fin 5) := Finset.univ \ S
  have hUS_disj : Disjoint U S := Finset.sdiff_disjoint
  have hUS_union : U ∪ S = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ S)
  have hU_card_le4 : U.card ≤ 4 := by
    have hsub : U ⊆ Finset.univ.erase div := fun a ha =>
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ hdivS), Finset.mem_univ a⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ div), Finset.card_fin] at this
    exact this
  have hS_card : S.card + U.card = 5 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_fin] at this
    dsimp only [U]
    omega
  -- Case 1: U.card = 0 (all 5 agents matched!)
  by_cases hU0 : U.card = 0
  · have hS_univ : S = Finset.univ := by
      have hU_empty : U = ∅ := Finset.card_eq_zero.mp hU0
      rw [← hUS_union, hU_empty, Finset.empty_union]
    have hf_bij : Function.Bijective f := by
      have hinj : Function.Injective f := fun a b hab =>
        hf_inj (by rw [hS_univ]; exact Finset.mem_univ a) (by rw [hS_univ]; exact Finset.mem_univ b) hab
      exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
    refine ⟨fun a => B (f a), ⟨?_, ?_⟩, fun a => (hf_acc a (by rw [hS_univ]; exact Finset.mem_univ a)).2⟩
    · intro a b hab
      exact hBpart.1 (f a) (f b) (fun h => hab (hf_bij.1 h))
    · ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      have hg : g ∈ Finset.univ.biUnion B := by rw [hBpart.2]; exact Finset.mem_univ g
      rcases Finset.mem_biUnion.mp hg with ⟨j, _, hgj⟩
      obtain ⟨a, rfl⟩ := hf_bij.2 j
      exact ⟨a, hgj⟩
  -- Case 2: 1 ≤ U.card ≤ 3 (single_balanced_loop directly!)
  by_cases hU3 : U.card ≤ 3
  · let taken : Finset (Fin m) := S.biUnion (fun a => B (f a))
    let M' : Finset (Fin m) := Finset.univ \ taken
    have hdisj_S : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (B (f a)) (B (f b)) := fun a ha b hb hab =>
      hBpart.1 (f a) (f b) (fun h => hab (hf_inj ha hb h))
    have hM'_H1 : (M'.filter (fun g : Fin m => g.val < 5)).card = U.card := by
      have h1 : M'.filter (fun g : Fin m => g.val < 5) = H1 m \ (taken ∩ H1 m) := by
        ext g; simp [M', H1]; tauto
      have h2 : taken ∩ H1 m = S.image (fun a => (⟨(f a).val, by omega⟩ : Fin m)) := by
        ext g
        simp only [taken, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, haS, hga⟩, hgH1⟩
          have hmem : g ∈ B (f a) ∩ H1 m := Finset.mem_inter.mpr ⟨hga, hgH1⟩
          rw [hBH1 (f a), Finset.mem_singleton] at hmem
          exact ⟨a, haS, hmem.symm⟩
        · rintro ⟨a, haS, rfl⟩
          have hmem : (⟨(f a).val, by omega⟩ : Fin m) ∈ B (f a) ∩ H1 m := by
            rw [hBH1 (f a)]; exact Finset.mem_singleton_self _
          exact ⟨⟨a, haS, (Finset.mem_inter.mp hmem).1⟩, (Finset.mem_inter.mp hmem).2⟩
      have hsub : taken ∩ H1 m ⊆ H1 m := Finset.inter_subset_right
      have hcard_t : (taken ∩ H1 m).card = S.card := by
        rw [h2, Finset.card_image_of_injOn]
        intro a ha b hb hab
        exact hf_inj (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb) (Fin.ext (congrArg (Fin.val : Fin m → ℕ) hab))
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      rw [hH1_card, hcard_t] at hadd
      rw [h1]
      omega
    have hM'_val : ∀ a ∈ U, (U.card : ℝ) + 1 < bundleVal (w a).val M' := by
      intro a haU
      have htaken_lt : bundleVal (w a).val taken < (S.card : ℝ) := by
        have hsum : bundleVal (w a).val taken = ∑ b ∈ S, bundleVal (w a).val (B (f b)) := by
          unfold bundleVal taken
          exact Finset.sum_biUnion (fun x hx y hy hxy => hdisj_S x hx y hy hxy)
        rw [hsum]
        have hSne : S.Nonempty := ⟨div, hdivS⟩
        calc ∑ b ∈ S, bundleVal (w a).val (B (f b))
            < ∑ _b ∈ S, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hSne (fun b hbS => by
              have hna := hno_envy a haU b hbS
              simp only [acc1, not_le] at hna; exact hna)
          _ = (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hadd : bundleVal (w a).val M' + bundleVal (w a).val taken = 6 := by
        unfold bundleVal M'
        rw [Finset.sum_sdiff (Finset.subset_univ taken)]
        exact htot6 a
      have hSU_r : (S.card : ℝ) + (U.card : ℝ) = 5 := by exact_mod_cast hS_card
      linarith
    obtain ⟨alloc, halloc_disj, halloc_cov, halloc_val⟩ :=
      single_balanced_loop (d := 6) (by decide) (by omega) w hR1 hR2
        U.card (by omega) hU3 U M' rfl hM'_H1 hM'_val
    let A : Fin 5 → Finset (Fin m) := fun a => if a ∈ S then B (f a) else alloc a
    refine ⟨A, ⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · simp only [A, if_pos ha, if_pos hb]; exact hdisj_S a ha b hb hab
      · simp only [A, if_pos ha, if_neg hb]
        rw [Finset.disjoint_left]
        intro g hga hgb
        have hgt : g ∈ taken := Finset.mem_biUnion.mpr ⟨a, ha, hga⟩
        have hgM' : g ∈ M' := by
          rw [← halloc_cov]
          exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩, hgb⟩
        exact (Finset.mem_sdiff.mp hgM').2 hgt
      · simp only [A, if_neg ha, if_pos hb]
        rw [Finset.disjoint_left]
        intro g hga hgb
        have hgt : g ∈ taken := Finset.mem_biUnion.mpr ⟨b, hb, hgb⟩
        have hgM' : g ∈ M' := by
          rw [← halloc_cov]
          exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩, hga⟩
        exact (Finset.mem_sdiff.mp hgM').2 hgt
      · simp only [A, if_neg ha, if_neg hb]
        exact halloc_disj a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
          b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩) hab
    · ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      by_cases hgt : g ∈ taken
      · rcases Finset.mem_biUnion.mp hgt with ⟨a, haS, hga⟩
        exact ⟨a, by simp only [A, if_pos haS]; exact hga⟩
      · have hgM' : g ∈ M' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hgt⟩
        rw [← halloc_cov] at hgM'
        rcases Finset.mem_biUnion.mp hgM' with ⟨a, haU, hga⟩
        have haNotS : a ∉ S := (Finset.mem_sdiff.mp haU).2
        exact ⟨a, by simp only [A, if_neg haNotS]; exact hga⟩
    · intro a
      by_cases ha : a ∈ S
      · simp only [A, if_pos ha]; exact (hf_acc a ha).2
      · simp only [A, if_neg ha]
        exact halloc_val a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
  -- Case 3: U.card = 4, so S = {div}! Use Half B + 2nd envy-free matching + single_balanced_loop!
  · have hU4 : U.card = 4 := by omega
    have hS1 : S.card = 1 := by omega
    have hSeq : S = {div} := by
      apply Finset.eq_of_subset_of_card_le
      · intro a ha; rw [Finset.mem_singleton]
        by_contra hne
        have : ({div, a} : Finset (Fin 5)).card ≤ S.card :=
          Finset.card_le_card (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exact hdivS; exact ha)
        rw [Finset.card_pair (Ne.symm hne)] at this; omega
      · rw [Finset.card_singleton, hS1]
    let j0 : Fin 5 := f div
    let D : Finset (Fin m) := B j0
    let r0 : Fin m := ⟨j0.val, by omega⟩
    have hU_lt1 : ∀ a ∈ U, bundleVal (w a).val D < 1 := by
      intro a haU
      have hna := hno_envy a haU div hdivS
      simp only [acc1, not_le] at hna; exact hna
    obtain ⟨div2, hdiv2U⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    obtain ⟨B4, hB4_disj, hB4_cov, hB4_H1, hB4_val⟩ := hHalfB div2 j0 (hU_lt1 div2 hdiv2U)
    -- Second envy-free matching: U (card 4) against Fin 4 (card 4) with divider div2
    let acc2 : Fin 5 → Fin 4 → Prop := fun a k => 1 ≤ bundleVal (w a).val (B4 k)
    obtain ⟨S2, f2, hS2_sub, hdiv2S2, hf2_inj, hf2_acc, hno_envy2⟩ :=
      envy_free_matching U (Finset.univ : Finset (Fin 4)) acc2 div2 hdiv2U
        (fun k _ => hB4_val k) (by rw [hU4, Finset.card_fin])
    let U2 : Finset (Fin 5) := U \ S2
    have hU2_card_le3 : U2.card ≤ 3 := by
      have hsub : U2 ⊆ U.erase div2 := fun a ha =>
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ hdiv2S2), (Finset.mem_sdiff.mp ha).1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hdiv2U, hU4] at this; exact this
    have hS2U2_card : S2.card + U2.card = 4 := by
      have := Finset.card_sdiff_add_card_eq_card hS2_sub
      rw [hU4] at this
      dsimp only [U2]
      omega
    have hdisj_S2 : ∀ a ∈ S2, ∀ b ∈ S2, a ≠ b → Disjoint (B4 (f2 a)) (B4 (f2 b)) :=
      fun a ha b hb hab => hB4_disj (f2 a) (f2 b) (fun h => hab (hf2_inj ha hb h))
    -- Subcase 3a: U2.card = 0 (all 4 agents in U matched!)
    by_cases hU2_0 : U2.card = 0
    · have hS2_eq_U : S2 = U := by
        have hU2e : U2 = ∅ := Finset.card_eq_zero.mp hU2_0
        have := Finset.sdiff_union_of_subset hS2_sub
        change U2 ∪ S2 = U at this
        rw [hU2e, Finset.empty_union] at this; exact this
      have hf2_img : S2.image f2 = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_image_of_injOn hf2_inj, hS2_eq_U, hU4, Finset.card_fin]
      let A : Fin 5 → Finset (Fin m) := fun a => if a = div then D else B4 (f2 a)
      refine ⟨A, ⟨?_, ?_⟩, ?_⟩
      · intro a b hab
        by_cases ha : a = div <;> by_cases hb : b = div
        · exact (hab (ha.trans hb.symm)).elim
        · simp only [A, if_pos ha, if_neg hb]
          rw [Finset.disjoint_left]; intro g hgD hgb
          have hmem : g ∈ Finset.univ.biUnion B4 := Finset.mem_biUnion.mpr ⟨f2 b, Finset.mem_univ _, hgb⟩
          rw [hB4_cov] at hmem; exact (Finset.mem_sdiff.mp hmem).2 hgD
        · simp only [A, if_neg ha, if_pos hb]
          rw [Finset.disjoint_left]; intro g hga hgD
          have hmem : g ∈ Finset.univ.biUnion B4 := Finset.mem_biUnion.mpr ⟨f2 a, Finset.mem_univ _, hga⟩
          rw [hB4_cov] at hmem; exact (Finset.mem_sdiff.mp hmem).2 hgD
        · simp only [A, if_neg ha, if_neg hb]
          have haS2 : a ∈ S2 := by rw [hS2_eq_U]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, by rw [hSeq]; simp [ha]⟩
          have hbS2 : b ∈ S2 := by rw [hS2_eq_U]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, by rw [hSeq]; simp [hb]⟩
          exact hdisj_S2 a haS2 b hbS2 hab
      · ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        by_cases hgD : g ∈ D
        · exact ⟨div, by simp [A, hgD]⟩
        · have hmem : g ∈ Finset.univ.biUnion B4 := by rw [hB4_cov]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hgD⟩
          rcases Finset.mem_biUnion.mp hmem with ⟨k, _, hgk⟩
          have hkimg : k ∈ S2.image f2 := by rw [hf2_img]; exact Finset.mem_univ k
          rcases Finset.mem_image.mp hkimg with ⟨a, haS2, rfl⟩
          have haNe : a ≠ div := by
            have haU := hS2_sub haS2
            have haNotS := (Finset.mem_sdiff.mp haU).2
            rw [hSeq] at haNotS; simpa using haNotS
          exact ⟨a, by simp only [A, if_neg haNe]; exact hgk⟩
      · intro a
        by_cases ha : a = div
        · subst ha; simp only [A, ↓reduceIte]; exact hBdiv j0
        · simp only [A, if_neg ha]
          have haS2 : a ∈ S2 := by rw [hS2_eq_U]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, by rw [hSeq]; simp [ha]⟩
          exact (hf2_acc a haS2).2
    -- Subcase 3b: 1 ≤ U2.card ≤ 3 (single_balanced_loop on U2!)
    · let taken2 : Finset (Fin m) := S2.biUnion (fun a => B4 (f2 a))
      let M'' : Finset (Fin m) := (Finset.univ \ D) \ taken2
      have htaken2_sub : taken2 ⊆ Finset.univ \ D := by
        intro g hg
        rcases Finset.mem_biUnion.mp hg with ⟨a, _, hga⟩
        rw [← hB4_cov]; exact Finset.mem_biUnion.mpr ⟨f2 a, Finset.mem_univ _, hga⟩
      have hM''_H1 : (M''.filter (fun g : Fin m => g.val < 5)).card = U2.card := by
        have hD_H1 : D ∩ H1 m = {r0} := hBH1 j0
        have hrem_H1 : (Finset.univ \ D) ∩ H1 m = H1 m \ {r0} := by
          ext g; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hgnotD, hgH1⟩
            refine ⟨hgH1, ?_⟩
            intro hgr0
            have hmem : g ∈ D ∩ H1 m := by rw [hD_H1]; exact Finset.mem_singleton.mpr hgr0
            exact hgnotD (Finset.mem_inter.mp hmem).1
          · rintro ⟨hgH1, hne⟩
            refine ⟨?_, hgH1⟩
            intro hgD
            have hmem : g ∈ D ∩ H1 m := Finset.mem_inter.mpr ⟨hgD, hgH1⟩
            rw [hD_H1, Finset.mem_singleton] at hmem
            exact hne hmem
        have h1 : M''.filter (fun g : Fin m => g.val < 5) = (H1 m \ {r0}) \ (taken2 ∩ (H1 m \ {r0})) := by
          ext g; simp only [M'', H1, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hnotD, hnotT⟩, hlt⟩
            refine ⟨⟨hlt, ?_⟩, fun h => hnotT h.1⟩
            intro hgr0
            have hmem : g ∈ D ∩ H1 m := by rw [hD_H1]; exact Finset.mem_singleton.mpr hgr0
            exact hnotD (Finset.mem_inter.mp hmem).1
          · rintro ⟨⟨hlt, hne⟩, hnot⟩
            refine ⟨⟨?_, ?_⟩, hlt⟩
            · intro hgD
              have hmem : g ∈ D ∩ H1 m := Finset.mem_inter.mpr ⟨hgD, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hlt⟩⟩
              rw [hD_H1, Finset.mem_singleton] at hmem; exact hne hmem
            · intro hgt; exact hnot ⟨hgt, hlt, hne⟩
        have hcard_t2 : (taken2 ∩ (H1 m \ {r0})).card = S2.card := by
          have hbi : taken2 ∩ (H1 m \ {r0}) = S2.biUnion (fun a => B4 (f2 a) ∩ (H1 m \ {r0})) := by
            ext g
            simp only [taken2, Finset.mem_inter, Finset.mem_biUnion]
            exact ⟨fun ⟨⟨a, ha, hg⟩, h⟩ => ⟨a, ha, hg, h⟩, fun ⟨a, ha, hg, h⟩ => ⟨⟨a, ha, hg⟩, h⟩⟩
          rw [hbi, Finset.card_biUnion (fun a ha b hb hab =>
            (hdisj_S2 a ha b hb hab).mono Finset.inter_subset_left Finset.inter_subset_left)]
          calc ∑ a ∈ S2, (B4 (f2 a) ∩ (H1 m \ {r0})).card
              = ∑ _a ∈ S2, 1 := Finset.sum_congr rfl (fun a _ => hB4_H1 (f2 a))
            _ = S2.card := by simp
        have hr0_H1 : r0 ∈ H1 m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j0.isLt⟩
        have hH1_rem_card : (H1 m \ {r0}).card = 4 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hr0_H1),
            Finset.card_singleton, hH1_card]
        have hadd := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right : taken2 ∩ (H1 m \ {r0}) ⊆ H1 m \ {r0})
        rw [hH1_rem_card, hcard_t2] at hadd
        rw [h1]
        omega
      have hM''_val : ∀ a ∈ U2, (U2.card : ℝ) + 1 < bundleVal (w a).val M'' := by
        intro a haU2
        have haU : a ∈ U := (Finset.mem_sdiff.mp haU2).1
        have hD_lt : bundleVal (w a).val D < 1 := hU_lt1 a haU
        have htaken2_lt : bundleVal (w a).val taken2 < (S2.card : ℝ) := by
          have hsum : bundleVal (w a).val taken2 = ∑ b ∈ S2, bundleVal (w a).val (B4 (f2 b)) := by
            unfold bundleVal taken2
            exact Finset.sum_biUnion (fun x hx y hy hxy => hdisj_S2 x hx y hy hxy)
          rw [hsum]
          have hS2ne : S2.Nonempty := ⟨div2, hdiv2S2⟩
          calc ∑ b ∈ S2, bundleVal (w a).val (B4 (f2 b))
              < ∑ _b ∈ S2, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hS2ne (fun b hbS2 => by
                have hna := hno_envy2 a haU2 b hbS2
                simp only [acc2, not_le] at hna; exact hna)
            _ = (S2.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hadd1 : bundleVal (w a).val M'' + bundleVal (w a).val taken2 = bundleVal (w a).val (Finset.univ \ D) := by
          unfold bundleVal M''; exact Finset.sum_sdiff htaken2_sub
        have hadd2 : bundleVal (w a).val (Finset.univ \ D) + bundleVal (w a).val D = 6 := by
          unfold bundleVal; rw [Finset.sum_sdiff (Finset.subset_univ D)]; exact htot6 a
        have hS2U2_r : (S2.card : ℝ) + (U2.card : ℝ) = 4 := by exact_mod_cast hS2U2_card
        linarith
      obtain ⟨alloc2, halloc2_disj, halloc2_cov, halloc2_val⟩ :=
        single_balanced_loop (d := 6) (by decide) (by omega) w hR1 hR2
          U2.card (by omega) hU2_card_le3 U2 M'' rfl hM''_H1 hM''_val
      let A : Fin 5 → Finset (Fin m) := fun a =>
        if a = div then D
        else if a ∈ S2 then B4 (f2 a)
        else alloc2 a
      refine ⟨A, ⟨?_, ?_⟩, ?_⟩
      · intro a b hab
        have hD_disj_S2 : ∀ c ∈ S2, Disjoint D (B4 (f2 c)) := fun c hc => by
          rw [Finset.disjoint_left]; intro g hgD hgc
          exact (Finset.mem_sdiff.mp (htaken2_sub (Finset.mem_biUnion.mpr ⟨c, hc, hgc⟩))).2 hgD
        have hD_disj_U2 : ∀ c ∈ U2, Disjoint D (alloc2 c) := fun c hc => by
          rw [Finset.disjoint_left]; intro g hgD hgc
          have hgM : g ∈ M'' := by rw [← halloc2_cov]; exact Finset.mem_biUnion.mpr ⟨c, hc, hgc⟩
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hgM).1).2 hgD
        have hS2_disj_U2 : ∀ c ∈ S2, ∀ d ∈ U2, Disjoint (B4 (f2 c)) (alloc2 d) := fun c hc d hd => by
          rw [Finset.disjoint_left]; intro g hgc hgd
          have hgM : g ∈ M'' := by rw [← halloc2_cov]; exact Finset.mem_biUnion.mpr ⟨d, hd, hgd⟩
          exact (Finset.mem_sdiff.mp hgM).2 (Finset.mem_biUnion.mpr ⟨c, hc, hgc⟩)
        have hmemU2 : ∀ c : Fin 5, c ≠ div → c ∉ S2 → c ∈ U2 := fun c hc1 hc2 =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, by rw [hSeq]; simp [hc1]⟩, hc2⟩
        by_cases ha : a = div <;> by_cases hb : b = div
        · exact (hab (ha.trans hb.symm)).elim
        · simp only [A, if_pos ha, if_neg hb]
          split_ifs with hbS2
          · exact hD_disj_S2 b hbS2
          · exact hD_disj_U2 b (hmemU2 b hb hbS2)
        · simp only [A, if_neg ha, if_pos hb]
          split_ifs with haS2
          · exact (hD_disj_S2 a haS2).symm
          · exact (hD_disj_U2 a (hmemU2 a ha haS2)).symm
        · by_cases haS2 : a ∈ S2 <;> by_cases hbS2 : b ∈ S2
          · simp only [A, if_neg ha, if_neg hb, if_pos haS2, if_pos hbS2]
            exact hdisj_S2 a haS2 b hbS2 hab
          · simp only [A, if_neg ha, if_neg hb, if_pos haS2, if_neg hbS2]
            exact hS2_disj_U2 a haS2 b (hmemU2 b hb hbS2)
          · simp only [A, if_neg ha, if_neg hb, if_neg haS2, if_pos hbS2]
            exact (hS2_disj_U2 b hbS2 a (hmemU2 a ha haS2)).symm
          · simp only [A, if_neg ha, if_neg hb, if_neg haS2, if_neg hbS2]
            exact halloc2_disj a (hmemU2 a ha haS2) b (hmemU2 b hb hbS2) hab
      · ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        by_cases hgD : g ∈ D
        · exact ⟨div, by simp [A, hgD]⟩
        · by_cases hgt : g ∈ taken2
          · rcases Finset.mem_biUnion.mp hgt with ⟨a, haS2, hga⟩
            have haNe : a ≠ div := by
              have haNotS := (Finset.mem_sdiff.mp (hS2_sub haS2)).2
              rw [hSeq] at haNotS; simpa using haNotS
            exact ⟨a, by simp only [A, if_neg haNe, if_pos haS2]; exact hga⟩
          · have hgM : g ∈ M'' := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hgD⟩, hgt⟩
            rw [← halloc2_cov] at hgM
            rcases Finset.mem_biUnion.mp hgM with ⟨a, haU2, hga⟩
            have haNotS2 : a ∉ S2 := (Finset.mem_sdiff.mp haU2).2
            have haNe : a ≠ div := by
              have haNotS := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp haU2).1).2
              rw [hSeq] at haNotS; simpa using haNotS
            exact ⟨a, by simp only [A, if_neg haNe, if_neg haNotS2]; exact hga⟩
      · intro a
        by_cases ha : a = div
        · subst ha; simp only [A, ↓reduceIte]; exact hBdiv j0
        · simp only [A, if_neg ha]
          by_cases haS2 : a ∈ S2
          · simp only [if_pos haS2]; exact (hf2_acc a haS2).2
          · simp only [if_neg haS2]
            exact halloc2_val a (Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, by rw [hSeq]; simp [ha]⟩, haS2⟩)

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

/-- Ordered unit-witness version of the 5-agent 1-out-of-6 MMS theorem. -/
theorem five_agent_one_out_of_six_mms_ordered (m : ℕ) (w : Fin 5 → UnitWitness m 6) :
    ∃ A : Fin 5 → Finset (Fin m), IsPartition 5 A ∧
      ∀ i : Fin 5, 1 ≤ bundleVal (w i).val (A i) := by
  -- Every UnitWitness m 6 forces 6 ≤ m (each of the 6 cells has value 1 > 0, hence is nonempty).
  have hm6 : 6 ≤ m := by
    have hne : ∀ c : Fin 6, 1 ≤ ((w ⟨0, by decide⟩).cell c).card := by
      intro c
      have hval := (w ⟨0, by decide⟩).cell_val c
      by_contra hlt
      have h0 : ((w ⟨0, by decide⟩).cell c).card = 0 := by omega
      rw [Finset.card_eq_zero.mp h0] at hval
      simp [bundleVal] at hval
    have hsum : ∑ c : Fin 6, ((w ⟨0, by decide⟩).cell c).card = m := by
      rw [← Finset.card_biUnion (fun a _ b _ hab => (w ⟨0, by decide⟩).cell_part.1 a b hab),
        (w ⟨0, by decide⟩).cell_part.2, Finset.card_univ, Fintype.card_fin]
    have hle : 6 ≤ ∑ c : Fin 6, ((w ⟨0, by decide⟩).cell c).card := by
      calc 6 = ∑ _c : Fin 6, 1 := by simp
        _ ≤ ∑ c : Fin 6, ((w ⟨0, by decide⟩).cell c).card := Finset.sum_le_sum (fun c _ => hne c)
    omega
  -- Step 1: Reduction R1 (if any agent has v(0) ≥ 1, give them {0} and invoke mms_4_of_5)
  by_cases hR1 : ∃ i : Fin 5, 1 ≤ (w i).val ⟨0, by omega⟩
  · obtain ⟨i0, hi0⟩ := hR1
    refine reduce_one_agent (n := 4) (by decide) (fun v hv => mms_4_of_5 v hv) w i0 {⟨0, by omega⟩} ?_ ?_
    · simp [bundleVal]; exact hi0
    · intro j _
      have h := (w j).mms_sdiff_singleton_ge_one (d := 5) (by decide) ⟨0, by omega⟩
      exact h.trans (mms_le_of_subtype_iff (fun _ => by simp) (w j).val 5 (by decide))
  push_neg at hR1
  -- All agents have v(0) < 1, hence every cell has ≥ 2 items, so 12 ≤ m!
  have hm12 : 12 ≤ m := by
    have hlt : ∀ g : Fin m, (w ⟨0, by decide⟩).val g < 1 := fun g =>
      lt_of_le_of_lt ((w ⟨0, by decide⟩).antitone (Nat.zero_le g.val)) (hR1 ⟨0, by decide⟩)
    have h := (w ⟨0, by decide⟩).card_ge_two_mul_of_lt_one hlt
    omega
  -- Step 2: Reduction R2 (if any agent has v(5) + v(6) ≥ 1, give them {5, 6} and invoke mms_4_of_5)
  by_cases hR2 : ∃ i : Fin 5, 1 ≤ (w i).val ⟨5, by omega⟩ + (w i).val ⟨6, by omega⟩
  · obtain ⟨i0, hi0⟩ := hR2
    have hne56 : (⟨5, by omega⟩ : Fin m) ≠ ⟨6, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
    refine reduce_one_agent (n := 4) (by decide) (fun v hv => mms_4_of_5 v hv) w i0
      {⟨5, by omega⟩, ⟨6, by omega⟩} ?_ ?_
    · simp [bundleVal, Finset.sum_pair hne56]; exact hi0
    · intro j _
      have hp2 : (w j).val ⟨5, by omega⟩ + (w j).val ⟨6, by omega⟩ ≤ 1 :=
        (w j).pigeonhole_two (by decide) (by omega)
      have h := (w j).mms_sdiff_pair_ge_one (d := 5) (by decide) ⟨5, by omega⟩ ⟨6, by omega⟩ hne56 hp2
      exact h.trans (mms_le_of_subtype_iff (fun _ => by simp [not_or]) (w j).val 5 (by decide))
  push_neg at hR2
  -- Step 3: Case 1 (∃ div with IsS1 ∧ IsS2) vs Case 2 (∀ a, ¬(IsS1 ∧ IsS2))
  by_cases hCase1 : ∃ div : Fin 5, IsS1 hm12 (w div) ∧ IsS2 hm12 (w div)
  · obtain ⟨div, hS1, hS2⟩ := hCase1
    have hK2 : IsK2 hm12 (w div) := isK2_of_isS2 hm12 (w div) hS2
    obtain ⟨B, hBpart, hBval, hBH1, hBpropR⟩ := halfA_case1 hm12 (w div) (hR1 div) (hR2 div) hS1 hK2
    exact assemble_five_agents hm12 w hR1 hR2 div B hBpart hBval hBH1
      (fun a j hlt => halfB_full_propR hm12 (w a) (hR1 a) (hR2 a) (B j) ⟨j.val, by omega⟩ j.isLt
        (hBH1 j) hlt (hBpropR j))
  · push_neg at hCase1
    let div : Fin 5 := ⟨0, by decide⟩
    have hnotS1S2 : ∀ a : Fin 5, ¬ (IsS1 hm12 (w a) ∧ IsS2 hm12 (w a)) :=
      fun a ⟨h1, h2⟩ => hCase1 a h1 h2
    have hHalfA : ∃ B : Fin 5 → Finset (Fin m),
        IsPartition 5 B ∧
        (∀ j : Fin 5, 1 ≤ bundleVal (w div).val (B j)) ∧
        (∀ j : Fin 5, B j ∩ H1 m = {⟨j.val, by omega⟩}) ∧
        (∀ j : Fin 5, HasAlmostPropR hm12 ⟨j.val, by omega⟩ (B j)) := by
      by_cases hSK : IsS1 hm12 (w div) ∧ IsK2 hm12 (w div)
      · obtain ⟨B, h1, h2, h3, h4⟩ := halfA_case1 hm12 (w div) (hR1 div) (hR2 div) hSK.1 hSK.2
        exact ⟨B, h1, h2, h3, fun j => Or.inl (h4 j)⟩
      · exact halfA_case2 hm12 (w div) (hR1 div) (hR2 div) hSK
    obtain ⟨B, hBpart, hBval, hBH1, hBpropR⟩ := hHalfA
    exact assemble_five_agents hm12 w hR1 hR2 div B hBpart hBval hBH1
      (fun a j hlt => halfB_almost_propR hm12 (w a) (hR1 a) (hR2 a) (hnotS1S2 a)
        (B j) ⟨j.val, by omega⟩ j.isLt (hBH1 j) hlt (hBpropR j))

/-- **Main Theorem**: For every finite set `M` of indivisible goods and every profile of
    nonnegative additive valuations of five agents, there exists a complete 5-partition
    giving every agent at least their 1-out-of-6 maximin share. -/
theorem five_agent_one_out_of_six_mms
    {M : Type*} [Fintype M] [DecidableEq M]
    (v : Fin 5 → M → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A : Fin 5 → Finset M, IsPartition 5 A ∧
      ∀ i : Fin 5, mms (v i) 6 (by decide) ≤ bundleVal (v i) (A i) :=
  reduce_to_ordered_unit_witness (n := 5) (d := 6) (by decide) (by decide)
    five_agent_one_out_of_six_mms_ordered v hv

end OrdinalMMS5
