import FkSlab.GridLemma

/-!
# §6 `overlapping_seed_connect` and Finite-Volume Lemma `grid`

This module completes:
1. `overlapping_seed_connect`: whenever `u + B_n` and `v + B_n` satisfy `seedEventAt n κ θ`
   (`κ ≥ 0.7`), `u + B_{n + R}` satisfies `armCapEventAt n R θ`, and they share a test ball
   `c + B_r`, their `seedEventAt` roots belong to the same `freePartition`-component inside
   `Λ` (in fact, inside `(u + B_n) ∪ (v + B_n)`!).
2. `lemma_grid_finite`: finite-volume Lemma `grid` (§6 of `proof.tex`) in `B_{N_ext}`
   (`N_ext ≥ 2 * λ * n`), using `onCoordPath` double-counting and half-open cube packing.
-/

namespace FkSlab

open FinGraph

private lemma card_translateRegion {d : ℕ} (v : Site d) (Λ : Finset (Site d)) :
    (translateRegion v Λ).card = Λ.card :=
  Finset.card_image_of_injective _ fun _ _ h => by
    funext i; have := congrFun h i; simp only [Pi.add_apply] at this; omega
open scoped Classical

/-! ### 1. `overlapping_seed_connect` -/

/-- Root-preserving version of `seedEventAt_implies_armR`: every vertex in the `freePartition`
cluster of a dense root `root` inside `u + B_n` has an `R`-arm inside `Λ`. -/
private lemma seedRoot_implies_armR {d n R : ℕ} {κ θ : ℝ} {u : Site d} {Λ : Finset (Site d)}
    (hd : 0 < d) (hsub : translateRegion u (Box d (n + R)) ⊆ Λ)
    (hsub_n : translateRegion u (Box d n) ⊆ Λ)
    (hn : 40 * R + 40 ≤ n) (hpos : 0 < κ * θ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ})
    (root : {x : Site d // x ∈ translateRegion u (Box d n)})
    (hroot : ∀ (c : Site d) (r : ℕ), isTestBall n (c - u) r →
      κ * θ * ((translateRegion c (Box d r)).card : ℝ) ≤
      (((translateRegion c (Box d r)).filter fun x =>
        ∃ hx : x ∈ translateRegion u (Box d n),
          (regionGraph (translateRegion u (Box d n))).connRel freePartition
            (resRegionCfg hsub_n ω) root ⟨x, hx⟩).card : ℝ)) :
    ∀ x : {x : Site d // x ∈ translateRegion u (Box d n)},
      (regionGraph (translateRegion u (Box d n))).connRel freePartition
        (resRegionCfg hsub_n ω) root x →
      ∀ hxR : translateRegion x.1 (Box d R) ⊆ Λ, hasArmR R x.1 hxR ω := by
  classical
  intro x hxr hxR
  let ax : Fin d := ⟨0, hd⟩
  let cPos : Site d := Function.update u ax (u ax + (n / 2 : ℕ))
  let cNeg : Site d := Function.update u ax (u ax - (n / 2 : ℕ))
  have htb_pos : isTestBall n (cPos - u) (n / 10) := by
    refine ⟨by have := Nat.div_add_mod n 10; have := Nat.mod_lt n (by norm_num : 0 < 10); linarith [show (n : ℝ) ≤ 20 * ((n / 10 : ℕ) : ℝ) by exact_mod_cast (by omega : n ≤ 20 * (n / 10))],
      by linarith [show 10 * ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast (by have := Nat.div_mul_le_self n 10; omega : 10 * (n / 10) ≤ n)],
      fun w hw => by
        rw [mem_translateRegion_iff, mem_Box_iff] at hw; rw [mem_Box_iff]; intro j
        have := hw j; dsimp only [cPos, Pi.sub_apply] at this; by_cases hj : j = ax
        · subst hj; simp at this; constructor <;> omega
        · simp [hj] at this; constructor <;> omega⟩
  have htb_neg : isTestBall n (cNeg - u) (n / 10) := by
    refine ⟨htb_pos.1, htb_pos.2.1, fun w hw => by
      rw [mem_translateRegion_iff, mem_Box_iff] at hw; rw [mem_Box_iff]; intro j
      have := hw j; dsimp only [cNeg, Pi.sub_apply] at this; by_cases hj : j = ax
      · subst hj; simp at this; constructor <;> omega
      · simp [hj] at this; constructor <;> omega⟩
  have hpos_ne : ((translateRegion cPos (Box d (n / 10))).filter fun y =>
      ∃ hy : y ∈ translateRegion u (Box d n), (regionGraph (translateRegion u (Box d n))).connRel freePartition (resRegionCfg hsub_n ω) root ⟨y, hy⟩).Nonempty := by
    apply Finset.card_pos.mp
    have hc : (0 : ℝ) < ((translateRegion cPos (Box d (n / 10))).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨cPos, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d _)⟩)
    exact Nat.cast_pos (α := ℝ).mp (lt_of_lt_of_le (mul_pos hpos hc) (hroot cPos (n / 10) htb_pos))
  have hneg_ne : ((translateRegion cNeg (Box d (n / 10))).filter fun y =>
      ∃ hy : y ∈ translateRegion u (Box d n), (regionGraph (translateRegion u (Box d n))).connRel freePartition (resRegionCfg hsub_n ω) root ⟨y, hy⟩).Nonempty := by
    apply Finset.card_pos.mp
    have hc : (0 : ℝ) < ((translateRegion cNeg (Box d (n / 10))).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨cNeg, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d _)⟩)
    exact Nat.cast_pos (α := ℝ).mp (lt_of_lt_of_le (mul_pos hpos hc) (hroot cNeg (n / 10) htb_neg))
  obtain ⟨y1, hy1⟩ := hpos_ne; obtain ⟨y2, hy2⟩ := hneg_ne
  rcases Finset.mem_filter.mp hy1 with ⟨hy1b, hy1n, hy1r⟩
  rcases Finset.mem_filter.mp hy2 with ⟨hy2b, hy2n, hy2r⟩
  have hy1_ax : u ax + (n / 2 : ℕ) - (n / 10 : ℕ) ≤ y1 ax := by
    have := (mem_Box_iff.mp (mem_translateRegion_iff.mp hy1b) ax).1; simp [cPos, Pi.sub_apply] at this; omega
  have hy2_ax : y2 ax ≤ u ax - (n / 2 : ℕ) + (n / 10 : ℕ) := by
    have := (mem_Box_iff.mp (mem_translateRegion_iff.mp hy2b) ax).2; simp [cNeg, Pi.sub_apply] at this; omega
  obtain ⟨y, hy_out, hxy⟩ : ∃ y : {w // w ∈ translateRegion u (Box d n)},
      y.1 ∉ translateRegion x.1 (Box d R) ∧
      (regionGraph (translateRegion u (Box d n))).connRel freePartition (resRegionCfg hsub_n ω) x y := by
    by_cases h1 : y1 ∈ translateRegion x.1 (Box d R)
    · refine ⟨⟨y2, hy2n⟩, fun h2 => ?_, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxr) hy2r⟩
      have a := mem_Box_iff.mp (mem_translateRegion_iff.mp h1) ax
      have b := mem_Box_iff.mp (mem_translateRegion_iff.mp h2) ax
      simp only [Pi.sub_apply] at a b; omega
    · exact ⟨⟨y1, hy1n⟩, h1, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxr) hy1r⟩
  have hxy_Λ := connRel_resRegion_mono hsub_n ω hxy
  have hx_in : x.1 ∈ translateRegion x.1 (Box d R) := mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d R)
  let resR := resRegionCfg hxR ω
  let P (a b : {w : Site d // w ∈ Λ}) : Prop :=
    (∃ (ha : a.1 ∈ translateRegion x.1 (Box d R)) (hb : b.1 ∈ translateRegion x.1 (Box d R)),
      (regionGraph (translateRegion x.1 (Box d R))).connRel freePartition resR ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
    ((∀ ha : a.1 ∈ translateRegion x.1 (Box d R), ∃ w : {w : Site d // w ∈ translateRegion x.1 (Box d R)},
        w.1 ∈ innerBoundary (translateRegion x.1 (Box d R)) ∧
        (regionGraph (translateRegion x.1 (Box d R))).connRel freePartition resR ⟨a.1, ha⟩ w) ∧
     (∀ hb : b.1 ∈ translateRegion x.1 (Box d R), ∃ w : {w : Site d // w ∈ translateRegion x.1 (Box d R)},
        w.1 ∈ innerBoundary (translateRegion x.1 (Box d R)) ∧
        (regionGraph (translateRegion x.1 (Box d R))).connRel freePartition resR ⟨b.1, hb⟩ w))
  have hP : ∀ a b, (regionGraph Λ).connRel freePartition ω a b → P a b := by
    intro a b h; induction h with
    | rel p q hpq =>
      rcases hpq with rfl | ⟨e, he, hend⟩
      · by_cases hp : p.1 ∈ translateRegion x.1 (Box d R)
        · exact Or.inl ⟨hp, hp, Relation.EqvGen.refl _⟩
        · exact Or.inr ⟨fun h => (hp h).elim, fun h => (hp h).elim⟩
      · by_cases hp : p.1 ∈ translateRegion x.1 (Box d R) <;> by_cases hq' : q.1 ∈ translateRegion x.1 (Box d R)
        · have heR : e.1 ∈ inducedEdges (translateRegion x.1 (Box d R)) := by
            rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
            · have hs : e.1.1 = p.1 := congrArg (fun z : {w : Site d // w ∈ Λ} => z.1) h1
              have hd' : stepPos e.1.1 e.1.2 = q.1 := congrArg (fun z : {w : Site d // w ∈ Λ} => z.1) h2
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hp, Finset.mem_univ _⟩, hd'.symm ▸ hq'⟩
            · have hs : e.1.1 = q.1 := congrArg (fun z : {w : Site d // w ∈ Λ} => z.1) h2
              have hd' : stepPos e.1.1 e.1.2 = p.1 := congrArg (fun z : {w : Site d // w ∈ Λ} => z.1) h1
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hq', Finset.mem_univ _⟩, hd'.symm ▸ hp⟩
          refine Or.inl ⟨hp, hq', Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, heR⟩, he, ?_⟩)⟩
          rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Λ} => z.1) h1),
              Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Λ} => z.1) h2)⟩
          · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Λ} => z.1) h2),
              Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Λ} => z.1) h1)⟩
        · refine Or.inr ⟨fun _ => ⟨⟨p.1, hp⟩, ?_, Relation.EqvGen.refl _⟩, fun h => (hq' h).elim⟩
          rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · have hs : e.1.1 = p.1 := congrArg Subtype.val h1; have hd' : stepPos e.1.1 e.1.2 = q.1 := congrArg Subtype.val h2
            exact Finset.mem_filter.mpr ⟨hp, e.1.2, Or.inl (by rwa [hs] at hd' ▸ hq')⟩
          · have hs : e.1.1 = q.1 := congrArg Subtype.val h2; have hd' : stepPos e.1.1 e.1.2 = p.1 := congrArg Subtype.val h1
            have hbk : Function.update p.1 e.1.2 (p.1 e.1.2 - 1) = q.1 := by
              funext j; dsimp only [stepPos] at hd'; by_cases hj : j = e.1.2
              · subst hj; rw [Function.update_self, ← hd', Function.update_self, hs]; ring
              · rw [Function.update_of_ne hj, ← hd', Function.update_of_ne hj, hs]
            exact Finset.mem_filter.mpr ⟨hp, e.1.2, Or.inr (hbk.symm ▸ hq')⟩
        · refine Or.inr ⟨fun h => (hp h).elim, fun _ => ⟨⟨q.1, hq'⟩, ?_, Relation.EqvGen.refl _⟩⟩
          rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · have hs : e.1.1 = p.1 := congrArg Subtype.val h1; have hd' : stepPos e.1.1 e.1.2 = q.1 := congrArg Subtype.val h2
            have hbk : Function.update q.1 e.1.2 (q.1 e.1.2 - 1) = p.1 := by
              funext j; dsimp only [stepPos] at hd'; by_cases hj : j = e.1.2
              · subst hj; rw [Function.update_self, ← hd', Function.update_self, hs]; ring
              · rw [Function.update_of_ne hj, ← hd', Function.update_of_ne hj, hs]
            exact Finset.mem_filter.mpr ⟨hq', e.1.2, Or.inr (hbk.symm ▸ hp)⟩
          · have hs : e.1.1 = q.1 := congrArg Subtype.val h2; have hd' : stepPos e.1.1 e.1.2 = p.1 := congrArg Subtype.val h1
            exact Finset.mem_filter.mpr ⟨hq', e.1.2, Or.inl (by rwa [hs] at hd' ▸ hp)⟩
        · exact Or.inr ⟨fun h => (hp h).elim, fun h => (hq' h).elim⟩
    | refl p => by_cases hp : p.1 ∈ translateRegion x.1 (Box d R); exact Or.inl ⟨hp, hp, Relation.EqvGen.refl _⟩; exact Or.inr ⟨fun h => (hp h).elim, fun h => (hp h).elim⟩
    | symm _ _ _ ih => rcases ih with ⟨ha, hb, h⟩ | ⟨h1, h2⟩; exact Or.inl ⟨hb, ha, Relation.EqvGen.symm _ _ h⟩; exact Or.inr ⟨h2, h1⟩
    | trans _ _ _ _ _ i1 i2 =>
      rcases i1 with ⟨ha, hb, h1⟩ | ⟨h1, h2⟩ <;> rcases i2 with ⟨hb', hc, h2'⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨ha, hc, Relation.EqvGen.trans _ _ _ h1 h2'⟩
      · exact Or.inr ⟨fun _ => by obtain ⟨w, hw, hrw⟩ := h3 hb; exact ⟨w, hw, Relation.EqvGen.trans _ _ _ h1 hrw⟩, h4⟩
      · exact Or.inr ⟨h1, fun _ => by obtain ⟨w, hw, hrw⟩ := h2 hb'; exact ⟨w, hw, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2') hrw⟩⟩
      · exact Or.inr ⟨h1, h4⟩
  rcases hP _ _ hxy_Λ with ⟨_, hyR, _⟩ | ⟨h0, _⟩
  · exact (hy_out hyR).elim
  · exact ⟨hx_in, h0 hx_in⟩

/-- Root-preserving version of `overlapping_seed_connect`. -/
lemma overlapping_seed_root_connect {d n R : ℕ} {κ θ : ℝ} {Λ : Finset (Site d)}
    (hd : 0 < d) (hn : 40 * R + 40 ≤ n) (hκ : (7 / 10 : ℝ) ≤ κ) (hθ : 0 < θ)
    {u v c : Site d} {r : ℕ}
    (hu_R : translateRegion u (Box d (n + R)) ⊆ Λ)
    (hv_R : translateRegion v (Box d (n + R)) ⊆ Λ)
    (htb_u : isTestBall n (c - u) r) (htb_v : isTestBall n (c - v) r)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ})
    (ru : {x : Site d // x ∈ translateRegion u (Box d n)})
    (hru : ∀ (c' : Site d) (r' : ℕ), isTestBall n (c' - u) r' →
      κ * θ * ((translateRegion c' (Box d r')).card : ℝ) ≤
      (((translateRegion c' (Box d r')).filter fun x =>
        ∃ hx : x ∈ translateRegion u (Box d n),
          (regionGraph (translateRegion u (Box d n))).connRel freePartition
            (resRegionCfg ((translateBox_sub_translateBox (fun _ => by omega)).trans hu_R) ω) ru ⟨x, hx⟩).card : ℝ))
    (rv : {x : Site d // x ∈ translateRegion v (Box d n)})
    (hrv : ∀ (c' : Site d) (r' : ℕ), isTestBall n (c' - v) r' →
      κ * θ * ((translateRegion c' (Box d r')).card : ℝ) ≤
      (((translateRegion c' (Box d r')).filter fun x =>
        ∃ hx : x ∈ translateRegion v (Box d n),
          (regionGraph (translateRegion v (Box d n))).connRel freePartition
            (resRegionCfg ((translateBox_sub_translateBox (fun _ => by omega)).trans hv_R) ω) rv ⟨x, hx⟩).card : ℝ))
    (hcap : armCapEventAt n R θ u hu_R ω) :
    ∃ (w : Site d),
      w ∈ translateRegion c (Box d r) ∧
      ∃ (hwu : w ∈ translateRegion u (Box d n)) (hwv : w ∈ translateRegion v (Box d n)),
        (regionGraph (translateRegion u (Box d n))).connRel freePartition
          (resRegionCfg ((translateBox_sub_translateBox (fun _ => by omega)).trans hu_R) ω) ru ⟨w, hwu⟩ ∧
        (regionGraph (translateRegion v (Box d n))).connRel freePartition
          (resRegionCfg ((translateBox_sub_translateBox (fun _ => by omega)).trans hv_R) ω) rv ⟨w, hwv⟩ := by
  classical
  have hu_n : translateRegion u (Box d n) ⊆ Λ := (translateBox_sub_translateBox (fun _ => by omega)).trans hu_R
  have hv_n : translateRegion v (Box d n) ⊆ Λ := (translateBox_sub_translateBox (fun _ => by omega)).trans hv_R
  have hpos : 0 < κ * θ := by positivity
  have harm_u := seedRoot_implies_armR hd hu_R hu_n hn hpos ω ru hru
  have harm_v := seedRoot_implies_armR hd hv_R hv_n hn hpos ω rv hrv
  let b := translateRegion c (Box d r)
  let Su := b.filter fun x => ∃ hx : x ∈ translateRegion u (Box d n),
    (regionGraph (translateRegion u (Box d n))).connRel freePartition (resRegionCfg hu_n ω) ru ⟨x, hx⟩
  let Sv := b.filter fun x => ∃ hx : x ∈ translateRegion v (Box d n),
    (regionGraph (translateRegion v (Box d n))).connRel freePartition (resRegionCfg hv_n ω) rv ⟨x, hx⟩
  let SA := b.filter fun x =>
    @Decidable.decide (∃ hx : translateRegion x (Box d R) ⊆ Λ, hasArmR R x hx ω) (Classical.propDecidable _)
  have hSu_sub : Su ⊆ SA := fun x hx => by
    rcases Finset.mem_filter.mp hx with ⟨hxb, hxn, hcr⟩
    have hxR : translateRegion x (Box d R) ⊆ Λ := fun w hw => hu_R (by
      rw [mem_translateRegion_iff, mem_Box_iff] at hxn hw ⊢; intro j
      have a := hxn j; have b' := hw j; simp only [Pi.sub_apply] at a b' ⊢; constructor <;> omega)
    exact Finset.mem_filter.mpr ⟨hxb, by simp only [decide_eq_true_eq]; exact ⟨hxR, harm_u ⟨x, hxn⟩ hcr hxR⟩⟩
  have hSv_sub : Sv ⊆ SA := fun x hx => by
    rcases Finset.mem_filter.mp hx with ⟨hxb, hxn, hcr⟩
    have hxR : translateRegion x (Box d R) ⊆ Λ := fun w hw => hv_R (by
      rw [mem_translateRegion_iff, mem_Box_iff] at hxn hw ⊢; intro j
      have a := hxn j; have b' := hw j; simp only [Pi.sub_apply] at a b' ⊢; constructor <;> omega)
    exact Finset.mem_filter.mpr ⟨hxb, by simp only [decide_eq_true_eq]; exact ⟨hxR, harm_v ⟨x, hxn⟩ hcr hxR⟩⟩
  have hSu_lb : κ * θ * (b.card : ℝ) ≤ (Su.card : ℝ) := hru c r htb_u
  have hSv_lb : κ * θ * (b.card : ℝ) ≤ (Sv.card : ℝ) := hrv c r htb_v
  have hSA_ub : (SA.card : ℝ) ≤ (11 / 10 : ℝ) * θ * (b.card : ℝ) := hcap c r htb_u
  have hb_pos : (0 : ℝ) < (b.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨c, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d r)⟩)
  have hinter_ne : (Su ∩ Sv).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hu_card : Su.card + Sv.card ≤ SA.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hemp)]
      exact Finset.card_le_card (Finset.union_subset hSu_sub hSv_sub)
    have hu_r : (Su.card : ℝ) + (Sv.card : ℝ) ≤ (SA.card : ℝ) := by exact_mod_cast hu_card
    nlinarith [hSu_lb, hSv_lb, hSA_ub, hb_pos, hκ, hθ]
  obtain ⟨w, hw⟩ := hinter_ne
  rcases Finset.mem_inter.mp hw with ⟨hwu', hwv'⟩
  rcases Finset.mem_filter.mp hwu' with ⟨hwb, hwu, hcru⟩
  rcases Finset.mem_filter.mp hwv' with ⟨_, hwv, hcrv⟩
  exact ⟨w, hwb, hwu, hwv, hcru, hcrv⟩

/-- **Shared-test-ball gluing lemma (§6 & §6.1)**:
whenever `u + B_n` and `v + B_n` both satisfy `seedEventAt n κ θ` (`κ ≥ 0.7`),
`u + B_{n + R}` satisfies `armCapEventAt n R θ`, and `c + B_r` is a test ball of BOTH boxes,
the two `seedEventAt` roots belong to the same `freePartition`-component inside `Λ`. -/
theorem overlapping_seed_connect {d n R : ℕ} {κ θ : ℝ} {Λ : Finset (Site d)}
    (hd : 0 < d) (hn : 40 * R + 40 ≤ n) (hκ : (7 / 10 : ℝ) ≤ κ) (hθ : 0 < θ)
    {u v c : Site d} {r : ℕ}
    (hu_R : translateRegion u (Box d (n + R)) ⊆ Λ)
    (hv_R : translateRegion v (Box d (n + R)) ⊆ Λ)
    (htb_u : isTestBall n (c - u) r) (htb_v : isTestBall n (c - v) r)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ})
    (hsu : seedEventAt n κ θ u ((translateBox_sub_translateBox (fun _ => by omega)).trans hu_R) ω)
    (hsv : seedEventAt n κ θ v ((translateBox_sub_translateBox (fun _ => by omega)).trans hv_R) ω)
    (hcap : armCapEventAt n R θ u hu_R ω) :
    ∃ (ru : {x : Site d // x ∈ translateRegion u (Box d n)})
      (rv : {x : Site d // x ∈ translateRegion v (Box d n)})
      (w : Site d),
      w ∈ translateRegion c (Box d r) ∧
      ∃ (hwu : w ∈ translateRegion u (Box d n)) (hwv : w ∈ translateRegion v (Box d n)),
        (regionGraph (translateRegion u (Box d n))).connRel freePartition
          (resRegionCfg ((translateBox_sub_translateBox (fun _ => by omega)).trans hu_R) ω) ru ⟨w, hwu⟩ ∧
        (regionGraph (translateRegion v (Box d n))).connRel freePartition
          (resRegionCfg ((translateBox_sub_translateBox (fun _ => by omega)).trans hv_R) ω) rv ⟨w, hwv⟩ := by
  obtain ⟨ru, hru⟩ := hsu
  obtain ⟨rv, hrv⟩ := hsv
  exact ⟨ru, rv, overlapping_seed_root_connect hd hn hκ hθ hu_R hv_R htb_u htb_v ω ru hru rv hrv hcap⟩

/-! ### 2. Coordinate-ordered path double-counting & finite-volume Lemma `grid` (§6) -/

/-- `w` lies on the coordinate-ordered path from `u` to `v` (switching coordinates `0, 1, ..., d - 1`). -/
def onCoordPath {d : ℕ} (u v w : Site d) : Prop :=
  ∃ k : Fin d,
    (∀ j : Fin d, j.val < k.val → v j = w j) ∧
    (∀ j : Fin d, k.val < j.val → u j = w j) ∧
    min (u k) (v k) ≤ w k ∧ w k ≤ max (u k) (v k)

/-- Double-counting bound: for any `w ∈ Box d L`, at most `d * (2 * L + 1)^(d + 1)` ordered
pairs `(u, v) ∈ (Box d L) × (Box d L)` have `onCoordPath u v w`. -/
lemma card_onCoordPath_le {d L : ℕ} (w : Site d) :
    (((Box d L).product (Box d L)).filter fun p =>
      @Decidable.decide (onCoordPath p.1 p.2 w) (Classical.propDecidable _)).card ≤
    d * (2 * L + 1) ^ (d + 1) := by
  classical
  let seg (k : Fin d) : Finset (Site d × Site d) :=
    ((Box d L).product (Box d L)).filter fun p =>
      (∀ j : Fin d, j.val < k.val → p.2 j = w j) ∧
      (∀ j : Fin d, k.val < j.val → p.1 j = w j)
  have hsub : ((Box d L).product (Box d L)).filter (fun p =>
        @Decidable.decide (onCoordPath p.1 p.2 w) (Classical.propDecidable _)) ⊆
      (Finset.univ : Finset (Fin d)).biUnion seg := by
    intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpB, hon⟩
    simp only [decide_eq_true_eq] at hon
    obtain ⟨k, h1, h2, _⟩ := hon
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hpB, h1, h2⟩⟩
  have hseg_le : ∀ k : Fin d, (seg k).card ≤ (2 * L + 1) ^ (d + 1) := by
    intro k
    let φ (p : Site d × Site d) : ℤ × (Fin d → ℤ) :=
      (p.2 k, fun j => if j.val < k.val then p.1 j else if k.val < j.val then p.2 j else p.1 k)
    have hinj : Set.InjOn φ ↑(seg k) := by
      intro p1 hp1 p2 hp2 hφ
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      have hfst : p1.2 k = p2.2 k := congrArg Prod.fst hφ
      have hsnd := fun j : Fin d => congrFun (congrArg Prod.snd hφ) j
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · by_cases hlt : j.val < k.val
        · have := hsnd j; simp only [φ, hlt, ↓reduceIte] at this; exact this
        · by_cases hgt : k.val < j.val
          · rw [h1.2 j hgt, h2.2 j hgt]
          · have hjk : j = k := Fin.ext (by omega)
            have := hsnd j; simp only [φ, hlt, hgt, ↓reduceIte] at this; rwa [hjk]
      · by_cases hlt : j.val < k.val
        · rw [h1.1 j hlt, h2.1 j hlt]
        · by_cases hgt : k.val < j.val
          · have := hsnd j; simp only [φ, hlt, hgt, ↓reduceIte] at this; exact this
          · have hjk : j = k := Fin.ext (by omega)
            rwa [hjk]
    let target := (Finset.Icc (-(L : ℤ)) (L : ℤ)).product (Box d L)
    have hmap : ∀ p ∈ seg k, φ p ∈ target := fun p hp => by
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hu, hv⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (mem_Box_iff.mp hv k),
        mem_Box_iff.mpr fun j => ?_⟩
      dsimp only [φ]; split_ifs
      · exact mem_Box_iff.mp hu j
      · exact mem_Box_iff.mp hv j
      · exact mem_Box_iff.mp hu k
    have ht_card : target.card = (2 * L + 1) ^ (d + 1) := by
      dsimp only [target]
      rw [Finset.product_eq_sprod, Finset.card_product, Int.card_Icc, card_Box]
      have : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
      rw [this, pow_succ']
    calc (seg k).card = ((seg k).image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ target.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmap)
      _ = (2 * L + 1) ^ (d + 1) := ht_card
  calc _ ≤ ((Finset.univ : Finset (Fin d)).biUnion seg).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin d)), (seg k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin d)), (2 * L + 1) ^ (d + 1) := Finset.sum_le_sum fun k _ => hseg_le k
    _ = d * (2 * L + 1) ^ (d + 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- If no site `w` with `onCoordPath u v w` fails `good`, then `u` and `v` are connected by a
nearest-neighbor chain of `good` sites inside `Box d L`. -/
lemma good_chain_of_onCoordPath {d L : ℕ} {u v : Site d}
    (hu : u ∈ Box d L) (hv : v ∈ Box d L)
    (good : Site d → Prop)
    (hgood : ∀ w ∈ Box d L, onCoordPath u v w → good w) :
    Relation.EqvGen (fun a b => a ∈ Box d L ∧ b ∈ Box d L ∧ good a ∧ good b ∧
      ∃ j : Fin d, (∀ i, i ≠ j → a i = b i) ∧ (b j - a j).natAbs = 1) u v := by
  let mix (k : ℕ) : Site d := fun j => if j.val < k then v j else u j
  have hmix_mem : ∀ k, mix k ∈ Box d L := fun k => mem_Box_iff.mpr fun j => by
    dsimp only [mix]; split_ifs; exact mem_Box_iff.mp hv j; exact mem_Box_iff.mp hu j
  have hprefix : ∀ k ≤ d, Relation.EqvGen (fun a b => a ∈ Box d L ∧ b ∈ Box d L ∧ good a ∧ good b ∧
      ∃ j : Fin d, (∀ i, i ≠ j → a i = b i) ∧ (b j - a j).natAbs = 1) u (mix k) := by
    intro k hk; induction k with
    | zero =>
      have : mix 0 = u := by funext j; simp [mix]
      rw [this]; exact Relation.EqvGen.refl _
    | succ k ih =>
      have h1 := ih (Nat.le_of_succ_le hk)
      let jk : Fin d := ⟨k, hk⟩
      have hseg : ∀ (m : ℕ) (t : ℤ), (t - u jk).natAbs = m →
          min (u jk) (v jk) ≤ t → t ≤ max (u jk) (v jk) →
          Relation.EqvGen (fun a b => a ∈ Box d L ∧ b ∈ Box d L ∧ good a ∧ good b ∧
            ∃ j : Fin d, (∀ i, i ≠ j → a i = b i) ∧ (b j - a j).natAbs = 1)
            (mix k) (Function.update (mix k) jk t) := by
        intro m; induction m with
        | zero =>
          intro t hm _ _
          have heq : Function.update (mix k) jk t = mix k := by
            funext j; by_cases hj : j = jk
            · subst hj; simp only [Function.update_self, mix]; rw [ite_eq_right (Nat.not_lt.mpr le_rfl)]; omega
            · exact Function.update_of_ne hj _ _
          rw [heq]; exact Relation.EqvGen.refl _
        | succ m ihm =>
          intro t hm hlo hhi
          let t' : ℤ := if u jk ≤ t then t - 1 else t + 1
          have ht'_d : (t' - u jk).natAbs = m := by dsimp only [t']; split_ifs <;> omega
          have hlo' : min (u jk) (v jk) ≤ t' := by dsimp only [t']; split_ifs <;> omega
          have hhi' : t' ≤ max (u jk) (v jk) := by dsimp only [t']; split_ifs <;> omega
          have hstep := ihm t' ht'_d hlo' hhi'
          have hmem_s : ∀ s : ℤ, min (u jk) (v jk) ≤ s → s ≤ max (u jk) (v jk) →
              Function.update (mix k) jk s ∈ Box d L ∧ good (Function.update (mix k) jk s) := fun s hs1 hs2 => by
            have hm_s : Function.update (mix k) jk s ∈ Box d L := mem_Box_iff.mpr fun j => by
              by_cases hj : j = jk
              · subst hj; rw [Function.update_self]
                have ha := mem_Box_iff.mp hu jk; have hb := mem_Box_iff.mp hv jk
                constructor <;> omega
              · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp (hmix_mem k) j
            refine ⟨hm_s, hgood _ hm_s ⟨jk,
              fun j hj => by
                have hne : j ≠ jk := fun h => by subst h; exact lt_irrefl _ hj
                rw [Function.update_of_ne hne]; dsimp only [mix]; rw [ite_eq_left hj],
              fun j hj => by
                have hne : j ≠ jk := fun h => by subst h; exact lt_irrefl _ hj
                rw [Function.update_of_ne hne]; dsimp only [mix]; rw [ite_eq_right (show ¬ j.val < k by dsimp only [jk] at hj; omega)],
              by rw [Function.update_self]; exact ⟨hs1, hs2⟩⟩⟩
          have ⟨hms1, hgs1⟩ := hmem_s t' hlo' hhi'
          have ⟨hms2, hgs2⟩ := hmem_s t hlo hhi
          have hrel : Relation.EqvGen (fun a b => a ∈ Box d L ∧ b ∈ Box d L ∧ good a ∧ good b ∧
              ∃ j : Fin d, (∀ i, i ≠ j → a i = b i) ∧ (b j - a j).natAbs = 1)
              (Function.update (mix k) jk t') (Function.update (mix k) jk t) :=
            Relation.EqvGen.rel _ _ ⟨hms1, hms2, hgs1, hgs2, jk,
              fun i hi => by rw [Function.update_of_ne hi, Function.update_of_ne hi],
              by rw [Function.update_self, Function.update_self]; dsimp only [t']; split_ifs <;> omega⟩
          exact Relation.EqvGen.trans _ _ _ hstep hrel
      have heq_m : Function.update (mix k) jk (v jk) = mix (k + 1) := by
        funext j; by_cases hj : j = jk
        · subst hj; simp [mix, jk]
        · rw [Function.update_of_ne hj]; dsimp only [mix]
          have hne : j.val ≠ k := fun h => hj (Fin.ext h)
          by_cases hlt : j.val < k
          · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
          · rw [ite_eq_right hlt, ite_eq_right (show ¬ j.val < k + 1 by omega)]
      have h2 := hseg (v jk - u jk).natAbs (v jk) rfl (min_le_right _ _) (le_max_right _ _)
      rw [heq_m] at h2
      exact Relation.EqvGen.trans _ _ _ h1 h2
  have hd_eq : mix d = v := by funext j; simp [mix, j.isLt]
  have := hprefix d le_rfl; rwa [hd_eq] at this

/-- Half-open integer cube of side `h` anchored at `h * k` (exact volume `h^d`). -/
def hGridCube {d : ℕ} (h : ℕ) (k : Site d) : Finset (Site d) :=
  (Finset.univ : Finset (Fin d)).pi (fun j => Finset.Ico (k j * (h : ℤ)) ((k j + 1) * (h : ℤ)))
    |>.image (fun f j => f j (Finset.mem_univ j))

lemma mem_hGridCube_iff {d h : ℕ} {k x : Site d} :
    x ∈ hGridCube h k ↔ ∀ j : Fin d, k j * (h : ℤ) ≤ x j ∧ x j < (k j + 1) * (h : ℤ) := by
  constructor
  · intro hx; rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
    intro j; exact Finset.mem_Ico.mp (Finset.mem_pi.mp hf j (Finset.mem_univ j))
  · intro hx
    exact Finset.mem_image.mpr ⟨fun j _ => x j, Finset.mem_pi.mpr fun j _ => Finset.mem_Ico.mpr (hx j), rfl⟩

lemma card_hGridCube {d h : ℕ} (k : Site d) : (hGridCube h k).card = h ^ d := by
  unfold hGridCube
  have hinj : Set.InjOn (fun (f : ∀ j ∈ (Finset.univ : Finset (Fin d)), ℤ) (j : Fin d) => f j (Finset.mem_univ j))
      ↑((Finset.univ : Finset (Fin d)).pi fun j => Finset.Ico (k j * (h : ℤ)) ((k j + 1) * (h : ℤ))) :=
    fun _ _ _ _ hfg => by funext j hj; exact congrFun hfg j
  rw [Finset.card_image_of_injOn hinj, Finset.card_pi]
  have heq : ∀ j : Fin d, (Finset.Ico (k j * (h : ℤ)) ((k j + 1) * (h : ℤ))).card = h := fun j => by
    rw [Int.card_Ico]; simp only [add_mul, one_mul, add_sub_cancel_left, Int.toNat_natCast]
  simp [heq]

lemma hGridCube_disjoint {d h : ℕ} (hh : 0 < h) {k₁ k₂ : Site d} (hne : k₁ ≠ k₂) :
    Disjoint (hGridCube h k₁) (hGridCube h k₂) := by
  refine Finset.disjoint_left.mpr fun x h1 h2 => hne ?_
  funext j
  have a := (mem_hGridCube_iff.mp h1) j
  have b := (mem_hGridCube_iff.mp h2) j
  have hh_z : (0 : ℤ) < (h : ℤ) := by omega
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **Finite-volume Lemma `grid` (§6 of `proof.tex`)**:
for any `d ≥ 1`, `R : ℕ`, `θ > 0`, `q ≥ 1`, `t ∈ (0, P]` (`P < 1`), `0 < s ≤ 1/10`, `κ ∈ [0.7, 1]`,
`n ≥ max 1000 (40 * R + 40)` with `16 * d / s ≤ n`, `lam ≥ 20` with `16 * d / s ≤ lam`,
and `N_ext ≥ 2 * lam * n`, if `wiredArmProb d R P q ≤ 1.05 * θ` and
`φ^1_{B_{2*N_ext}, t, q}(¬ G_n(κ)) + capErr(n, R, θ) ≤ c₀ * s^2 / lam`, then
`E^1_{B_{N_ext}, t, q}[delDist (G_{lam * n}(κ * (1 - s)))] ≥ c₁ * s^2 * lam^{d - 1}`. -/
theorem lemma_grid_finite {d n R lam N_ext : ℕ} {θ t P q s κ : ℝ}
    (hd : 0 < d) (hq : 1 ≤ q) (ht0 : 0 < t) (htP : t ≤ P) (hP1 : P < 1)
    (hθ : 0 < θ) (hs0 : 0 < s) (hs1 : s ≤ 1 / 10)
    (hκ_lo : (7 / 10 : ℝ) ≤ κ) (hκ_hi : κ ≤ 1)
    (hn_big : max 1000 (40 * R + 40) ≤ n)
    (hn_s : 16 * (d : ℝ) / s ≤ (n : ℝ))
    (hlam_big : 20 ≤ lam)
    (hlam_s : 16 * (d : ℝ) / s ≤ (lam : ℝ))
    (hθ_n : (2 : ℝ) ≤ θ * ((n / 20 : ℕ) : ℝ) ^ d)
    (hNext : 2 * lam * n ≤ N_ext)
    (hR_arm : wiredArmProb d R P q ≤ (105 / 100 : ℝ) * θ)
    (hbad_fine :
      let c₀ : ℝ := (1 : ℝ) / (2 * 75 * (d : ℝ) * 8 * (20 : ℝ) ^ d)
      let c_kl : ℝ := (11 / 10 : ℝ) * θ * Real.log ((11 / 10 : ℝ) / (105 / 100 : ℝ)) - (5 / 100 : ℝ) * θ
      let s_res : ℕ := 2 * R + 3
      let m_min : ℕ := n / (20 * s_res)
      (regionGraph (Box d (2 * N_ext))).fkEventProb (wiredPartition (Box d (2 * N_ext))) t q
        (fun ω => ¬ seedEvent n κ θ (Box_subset_Box_lat (by nlinarith)) ω) +
      ((Box d n).card : ℝ) * ((n + 1 : ℕ) : ℝ) * ((s_res : ℝ) ^ d) *
        Real.exp (-((max m_min 2 - 2 : ℕ) : ℝ) ^ d * c_kl) ≤
      c₀ * s ^ 2 / (lam : ℝ)) :
    let c₁ : ℝ := (1 : ℝ) / (2 * 75 * (d : ℝ) * 8 * (85 : ℝ) ^ d * (20 : ℝ) ^ d)
    c₁ * s ^ 2 * (lam : ℝ) ^ (d - 1) ≤
    (regionGraph (Box d N_ext)).fkExpect (wiredPartition (Box d N_ext)) t q
      (fun ω => (delDist (seedEvent (lam * n) (κ * (1 - s)) θ (Box_subset_Box_lat (by nlinarith))) ω : ℝ)) := by
  classical
  intro c₁
  have ht1 : t < 1 := lt_of_le_of_lt htP hP1
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let c₀ : ℝ := (1 : ℝ) / (2 * 75 * (d : ℝ) * 8 * (20 : ℝ) ^ d)
  let c_kl : ℝ := (11 / 10 : ℝ) * θ * Real.log ((11 / 10 : ℝ) / (105 / 100 : ℝ)) - (5 / 100 : ℝ) * θ
  let s_res : ℕ := 2 * R + 3
  let m_min : ℕ := n / (20 * s_res)
  let capErr : ℝ := ((Box d n).card : ℝ) * ((n + 1 : ℕ) : ℝ) * ((s_res : ℝ) ^ d) *
    Real.exp (-((max m_min 2 - 2 : ℕ) : ℝ) ^ d * c_kl)
  let h : ℕ := n / 40
  let r : ℕ := (5 * h - 1) / 2
  let L_g : ℕ := (9 * lam * n) / (10 * h)
  let Γ : Finset (Site d) := Box d L_g
  let Λ_N : Finset (Site d) := Box d N_ext
  let Λ_big : Finset (Site d) := Box d (lam * n)
  let G_big := seedEvent (d := d) (lam * n) (κ * (1 - s)) θ (Λ := Box d N_ext) (Box_subset_Box_lat (by nlinarith : lam * n ≤ N_ext))
  -- Elementary scale bounds.
  have hn1000 : 1000 ≤ n := (le_max_left _ _).trans hn_big
  have hn40R : 40 * R + 40 ≤ n := (le_max_right _ _).trans hn_big
  have hh25 : 25 ≤ h := by dsimp only [h]; omega
  have h40h_le : 40 * h ≤ n := by dsimp only [h]; exact Nat.mul_div_le n 40
  have hn_le_41h : 25 * n ≤ 1039 * h := by
    have h1 := Nat.div_add_mod n 40; have h2 := Nat.mod_lt n (by norm_num : 0 < 40)
    have h3 : n ≤ 40 * h + 39 := by dsimp only [h]; omega
    nlinarith [hh25, h3]
  have h2r1_le : 2 * r + 1 ≤ 5 * h := by dsimp only [r]; omega
  have h5h_le : 5 * h - 1 ≤ 2 * r + 1 := by dsimp only [r]; omega
  have hr_lo : n / 20 ≤ r := by omega
  have hr_hi : r ≤ n / 10 := by omega
  have hR_le_h : R ≤ h := by dsimp only [h]; omega
  have hLg_h_le : L_g * h ≤ (9 * lam * n) / 10 := by
    have h1 : (9 * lam * n) / (10 * h) * (10 * h) ≤ 9 * lam * n := Nat.div_mul_le_self _ _
    have h2 : (9 * lam * n) / (10 * h) * h * 10 ≤ 9 * lam * n := by linarith
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 10)).mpr h2
  have hLg_lo : 35 * lam ≤ L_g := by
    have h1 := Nat.div_add_mod (9 * lam * n) (10 * h)
    have h2 := Nat.mod_lt (9 * lam * n) (show 0 < 10 * h by omega)
    dsimp only [L_g]; nlinarith [h40h_le, hlam_big]
  have hLg_hi : 250 * L_g ≤ 9351 * lam := by
    have h1 : L_g * (10 * h) ≤ 9 * lam * n := by dsimp only [L_g]; exact Nat.div_mul_le_self _ _
    have h2 : 250 * L_g * h ≤ 9351 * lam * h := by nlinarith [h1, hn_le_41h]
    exact Nat.le_of_mul_le_mul_right h2 (by omega : 0 < h)
  have h2Lg1_hi : 2 * L_g + 1 ≤ 75 * lam := by omega
  have h2Lg1_lo : 70 * lam ≤ 2 * L_g + 1 := by omega
  have hΓ_card : Γ.card = (2 * L_g + 1) ^ d := card_Box d L_g
  have hΓ_pos : (0 : ℝ) < (Γ.card : ℝ) := by rw [hΓ_card]; positivity
  -- Grid centers `ctr v = h * v` fit inside `Λ_big` with `n + R` margin.
  let ctr (v : Site d) : Site d := fun j => (h : ℤ) * v j
  have hsub_nR : ∀ v ∈ Γ, translateRegion (ctr v) (Box d (n + R)) ⊆ Λ_big := by
    intro v hv w hw; rw [mem_Box_iff]; intro j
    have hv' := mem_Box_iff.mp hv j; have hw' := mem_Box_iff.mp (mem_translateRegion_iff.mp hw) j
    simp only [ctr, Pi.sub_apply] at hw'
    have h1 : (h : ℤ) * L_g ≤ ((9 * lam * n) / 10 : ℕ) := by exact_mod_cast (by nlinarith [hLg_h_le] : h * L_g ≤ (9 * lam * n) / 10)
    have h3 : ((9 * lam * n) / 10 : ℕ) + (n + R) ≤ lam * n := by
      have hdiv : ((9 * lam * n) / 10) * 10 ≤ 9 * lam * n := Nat.div_mul_le_self _ _
      have h20 : 20 * n ≤ lam * n := Nat.mul_le_mul_right n hlam_big
      have hR_le_n : R ≤ n := by omega
      have hmul : 10 * (((9 * lam * n) / 10) + (n + R)) ≤ 10 * (lam * n) := by
        calc 10 * (((9 * lam * n) / 10) + (n + R))
            = (9 * lam * n) / 10 * 10 + 10 * (n + R) := by ring
          _ ≤ 9 * lam * n + 20 * n := by omega
          _ ≤ 9 * lam * n + lam * n := Nat.add_le_add_left h20 _
          _ = 10 * (lam * n) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by norm_num : 0 < 10)
    have h3z : ((9 * lam * n) / 10 : ℤ) + ((n + R : ℕ) : ℤ) ≤ (lam * n : ℕ) := by exact_mod_cast h3
    have hlo : -((h : ℤ) * (L_g : ℤ)) ≤ (h : ℤ) * v j := by
      have := mul_le_mul_of_nonneg_left hv'.1 (Int.natCast_nonneg h); linarith
    have hhi : (h : ℤ) * v j ≤ (h : ℤ) * (L_g : ℤ) :=
      mul_le_mul_of_nonneg_left hv'.2 (Int.natCast_nonneg h)
    constructor <;> linarith
  have hln_N : lam * n ≤ N_ext := by
    have h2 : lam * n ≤ 2 * (lam * n) := Nat.le_mul_of_pos_left _ (by norm_num)
    exact h2.trans (by simpa [mul_assoc] using hNext)
  have hsub_nR_N : ∀ v ∈ Γ, translateRegion (ctr v) (Box d (n + R)) ⊆ Λ_N :=
    fun v hv => (hsub_nR v hv).trans (Box_subset_Box_lat (by nlinarith))
  have hsub_n_N : ∀ v ∈ Γ, translateRegion (ctr v) (Box d n) ⊆ Λ_N :=
    fun v hv => (translateBox_sub_translateBox (fun _ => by omega)).trans (hsub_nR_N v hv)
  have hsub_n_big : ∀ v ∈ Γ, translateRegion (ctr v) (Box d n) ⊆ Λ_big :=
    fun v hv => (translateBox_sub_translateBox (fun _ => by omega)).trans (hsub_nR v hv)
  -- Shared test ball for adjacent grid centers.
  have htb_self : isTestBall n (0 : Site d) r := by
    refine ⟨?_, ?_, fun w hw => by
      rw [mem_translateRegion_iff] at hw
      exact Box_subset_Box_lat (by omega : r ≤ 9 * n / 10) (by simpa using hw)⟩
    · have := Nat.div_add_mod n 20; have := Nat.mod_lt n (by norm_num : 0 < 20)
      linarith [show (n : ℝ) ≤ 20 * (r : ℝ) by exact_mod_cast (by omega : n ≤ 20 * r)]
    · linarith [show 10 * (r : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 10 * r ≤ n)]
  have htb_adj : ∀ u v : Site d, (∃ j : Fin d, (∀ i, i ≠ j → u i = v i) ∧ (v j - u j).natAbs = 1) →
      isTestBall n (ctr u - ctr v) r := by
    rintro u v ⟨j, hsame, hdiff⟩
    refine ⟨htb_self.1, htb_self.2.1, fun w hw => by
      rw [mem_translateRegion_iff, mem_Box_iff] at hw; rw [mem_Box_iff]; intro i
      have hi := hw i; simp only [ctr, Pi.sub_apply] at hi
      by_cases hij : i = j
      · subst hij
        have hmul : (h : ℤ) * u i - (h : ℤ) * v i = (h : ℤ) * (u i - v i) := by ring
        rw [hmul] at hi
        have hstep : u i - v i = 1 ∨ u i - v i = -1 := by omega
        rcases hstep with h1 | h1
        · rw [h1, mul_one] at hi; constructor <;> omega
        · rw [h1, mul_neg_one] at hi; constructor <;> omega
      · have heq : u i = v i := hsame i hij
        rw [heq, sub_self, sub_zero] at hi
        constructor <;> omega⟩
  -- Non-fine probability per center `v ∈ Γ`.
  let fine (v : Site d) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ_N}) : Prop :=
    ∃ hv : v ∈ Γ,
      seedEventAt n κ θ (ctr v) (hsub_n_N v hv) ω ∧
      armCapEventAt n R θ (ctr v) (hsub_nR_N v hv) ω
  have hP_not_fine : ∀ v ∈ Γ,
      (regionGraph Λ_N).fkEventProb (wiredPartition Λ_N) t q (fun ω => ¬ fine v ω) ≤
      c₀ * s ^ 2 / (lam : ℝ) := by
    intro v hv
    have hu_big : Λ_N ⊆ translateRegion (ctr v) (Box d (2 * N_ext)) := by
      intro w hw; rw [mem_translateRegion_iff, mem_Box_iff]; intro j
      have h1 := mem_Box_iff.mp hw j
      have h0 := mem_Box_iff.mp (hsub_n_N v hv (mem_translateRegion_iff.mpr (show ctr v - ctr v ∈ Box d n by rw [sub_self]; exact zero_mem_Box d n))) j
      simp only [Pi.sub_apply]; constructor <;> omega
    have h1 := fkEventProb_seedEventAt_wired_le (κ := κ) (θ := θ) hd ht0 ht1 hq (hsub_n_N v hv) hu_big
    have h2 := fk_arm_cap_bound_at hd hθ ht0 htP hP1 hq hR_arm
      (ctr v) (hsub_nR_N v hv) (wiredPartition Λ_N)
      (fun x hx a b hr => by
        rcases hr with rfl | ⟨ha, hb⟩
        · exact Or.inl rfl
        · right
          have hnot : ∀ w : Site d, w ∈ innerBoundary Λ_N →
              w ∉ translateRegion x (Box d R) \ innerBoundary (translateRegion x (Box d R)) := by
            intro w hwb hmem; rcases Finset.mem_sdiff.mp hmem with ⟨hwr, hwnb⟩
            rw [mem_innerBoundary_Box_iff] at hwb
            rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff] at hwnb
            apply hwnb; refine ⟨mem_translateRegion_iff.mp hwr, ?_⟩
            obtain ⟨_, j, hj | hj⟩ := hwb
            · have hxp : Function.update x j (x j + (R : ℤ)) ∈ Λ_N :=
                hsub_nR_N v hv (mem_translateRegion_iff.mpr (mem_Box_iff.mpr fun i => by
                  have hxi := mem_Box_iff.mp (mem_translateRegion_iff.mp hx) i
                  simp only [Pi.sub_apply] at hxi ⊢
                  by_cases hij : i = j
                  · subst hij; simp [Function.update_self]; constructor <;> omega
                  · simp [Function.update_of_ne hij]; constructor <;> omega))
              have hxb := (mem_Box_iff.mp hxp j).2; simp [Function.update_self] at hxb
              have hwrj := (mem_Box_iff.mp (mem_translateRegion_iff.mp hwr) j).2
              simp only [Pi.sub_apply] at hwrj
              exact ⟨j, Or.inl (by simp only [Pi.sub_apply]; omega)⟩
            · have hxm : Function.update x j (x j - (R : ℤ)) ∈ Λ_N :=
                hsub_nR_N v hv (mem_translateRegion_iff.mpr (mem_Box_iff.mpr fun i => by
                  have hxi := mem_Box_iff.mp (mem_translateRegion_iff.mp hx) i
                  simp only [Pi.sub_apply] at hxi ⊢
                  by_cases hij : i = j
                  · subst hij; simp [Function.update_self]; constructor <;> omega
                  · simp [Function.update_of_ne hij]; constructor <;> omega))
              have hxb := (mem_Box_iff.mp hxm j).1; simp [Function.update_self] at hxb
              have hwrj := (mem_Box_iff.mp (mem_translateRegion_iff.mp hwr) j).1
              simp only [Pi.sub_apply] at hwrj
              exact ⟨j, Or.inr (by simp only [Pi.sub_apply]; omega)⟩
          exact ⟨hnot a.1 ha, hnot b.1 hb⟩)
    have hsub_u : (regionGraph Λ_N).fkEventProb (wiredPartition Λ_N) t q (fun ω => ¬ fine v ω) ≤
        (regionGraph Λ_N).fkEventProb (wiredPartition Λ_N) t q (fun ω => ¬ seedEventAt n κ θ (ctr v) (hsub_n_N v hv) ω) +
        (regionGraph Λ_N).fkEventProb (wiredPartition Λ_N) t q (fun ω => ¬ armCapEventAt n R θ (ctr v) (hsub_nR_N v hv) ω) := by
      unfold fkEventProb; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hnn := (regionGraph Λ_N).fkProb_nonneg (wiredPartition Λ_N) ht0.le ht1.le hq0 ω
      by_cases hnf : ¬ fine v ω
      · rw [ite_eq_left hnf]
        by_cases hns : ¬ seedEventAt n κ θ (ctr v) (hsub_n_N v hv) ω
        · rw [ite_eq_left hns]; split_ifs <;> linarith
        · have hnc : ¬ armCapEventAt n R θ (ctr v) (hsub_nR_N v hv) ω := fun hc =>
            hnf ⟨hv, not_not.mp hns, hc⟩
          rw [ite_eq_right hns, ite_eq_left hnc, zero_add]
      · rw [ite_eq_right hnf]; split_ifs <;> linarith
    exact hsub_u.trans ((add_le_add h1 h2).trans hbad_fine)
  -- Each edge `e` lies in at most `85^d` boxes `ctr v + B_n` (`v ∈ Γ`).
  have hedge_overlap : ∀ (e : LatticeEdge d),
      (Γ.filter fun v => e ∈ inducedEdges (translateRegion (ctr v) (Box d n))).card ≤ 85 ^ d := by
    intro e
    have hsub : Γ.filter (fun v => e ∈ inducedEdges (translateRegion (ctr v) (Box d n))) ⊆
        ((Finset.univ : Finset (Fin d)).pi (fun j => Finset.Icc (e.1 j / (h : ℤ) - 42) (e.1 j / (h : ℤ) + 42))).image
          (fun f j => f j (Finset.mem_univ j)) := by
      intro v hv
      have hmem := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).1).1
      have hbox := mem_Box_iff.mp (mem_translateRegion_iff.mp hmem)
      refine Finset.mem_image.mpr ⟨fun j _ => v j, Finset.mem_pi.mpr fun j _ => Finset.mem_Icc.mpr ?_, rfl⟩
      have hj := hbox j; simp only [ctr, Pi.sub_apply] at hj
      have hh_z : (0 : ℤ) < (h : ℤ) := by omega
      have hdm := Int.emod_add_mul_ediv (e.1 j) (h : ℤ)
      have hnn := Int.emod_nonneg (e.1 j) hh_z.ne'
      have hlt := Int.emod_lt_of_pos (e.1 j) hh_z
      have hn42 : (n : ℤ) ≤ 42 * (h : ℤ) := by exact_mod_cast (by omega : n ≤ 42 * h)
      constructor <;> nlinarith
    have hinj : Set.InjOn (fun (f : ∀ j ∈ (Finset.univ : Finset (Fin d)), ℤ) (j : Fin d) => f j (Finset.mem_univ j)) Set.univ :=
      fun _ _ _ _ hfg => by funext j hj; exact congrFun hfg j
    refine (Finset.card_le_card hsub).trans_eq ?_
    rw [Finset.card_image_of_injOn (hinj.mono (Set.subset_univ _)), Finset.card_pi]
    simp [Int.card_Icc, show ∀ j : Fin d, (e.1 j / (h : ℤ) + 42 + 1 - (e.1 j / (h : ℤ) - 42)).toNat = 85 by intro j; omega]
  -- Proof by contradiction!
  by_contra hlt_del; push Not at hlt_del
  -- For every `ω`, pick a minimum-deletion configuration `ω' ≤ ω` with `¬ G_big ω'` and `openCount ω - openCount ω' = delDist G_big ω`.
  have hex_del : ∀ ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ_N},
      ∃ ω' : Config {e : LatticeEdge d // e ∈ inducedEdges Λ_N},
        ω' ≤ ω ∧ ¬ G_big ω' ∧ openCount ω - openCount ω' = delDist G_big ω := fun ω => by
    have hfalse : ¬ G_big (fun _ => false) := by
      rintro ⟨root, hroot⟩
      have htb0 : isTestBall (lam * n) (0 : Site d) ((lam * n) / 10) := by
        have hln10 : 10 ≤ lam * n := by nlinarith
        refine ⟨by have := Nat.div_add_mod (lam * n) 10; have := Nat.mod_lt (lam * n) (by norm_num : 0 < 10); linarith [show ((lam * n : ℕ) : ℝ) ≤ 20 * (((lam * n) / 10 : ℕ) : ℝ) by exact_mod_cast (by omega : lam * n ≤ 20 * ((lam * n) / 10))],
          by linarith [show 10 * (((lam * n) / 10 : ℕ) : ℝ) ≤ ((lam * n : ℕ) : ℝ) by exact_mod_cast (by have := Nat.div_mul_le_self (lam * n) 10; omega : 10 * ((lam * n) / 10) ≤ lam * n)],
          fun w hw => Box_subset_Box_lat (by omega : (lam * n) / 10 ≤ 9 * (lam * n) / 10) (by rw [mem_translateRegion_iff] at hw; simpa using hw)⟩
      have h0 := hroot 0 ((lam * n) / 10) htb0
      have hln_N : lam * n ≤ N_ext := by
        have h2 : lam * n ≤ 2 * (lam * n) := Nat.le_mul_of_pos_left _ (by norm_num)
        exact h2.trans (by simpa [mul_assoc] using hNext)
      have h1 : (((translateRegion (0 : Site d) (Box d ((lam * n) / 10))).filter fun x =>
          ∃ hx : x ∈ Box d (lam * n), (regionGraph (Box d (lam * n))).connRel freePartition
            (resRegionCfg (Box_subset_Box_lat hln_N) (fun _ => false)) root ⟨x, hx⟩).card : ℝ) ≤ 1 := by
        have hsub : ((translateRegion (0 : Site d) (Box d ((lam * n) / 10))).filter fun x =>
          ∃ hx : x ∈ Box d (lam * n), (regionGraph (Box d (lam * n))).connRel freePartition
            (resRegionCfg (Box_subset_Box_lat hln_N) (fun _ => false)) root ⟨x, hx⟩) ⊆ {root.1} := by
          intro x hx; rcases Finset.mem_filter.mp hx with ⟨_, hxn, hcr⟩
          refine Finset.mem_singleton.mpr ?_
          have hEq : ∀ a b, (regionGraph (Box d (lam * n))).connRel freePartition (fun _ => false) a b → a = b := by
            intro a b hr; induction hr with
            | rel _ _ hpq => rcases hpq with rfl | ⟨_, hc, _⟩; rfl; cases hc
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
          exact (congrArg Subtype.val (hEq root ⟨x, hxn⟩ hcr)).symm
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      have hgt1 : (1 : ℝ) < κ * (1 - s) * θ * ((translateRegion (0 : Site d) (Box d ((lam * n) / 10))).card : ℝ) := by
        have hcard_ge : ((n / 20 : ℕ) : ℝ) ^ d ≤ ((translateRegion (0 : Site d) (Box d ((lam * n) / 10))).card : ℝ) := by
          rw [card_translateRegion, card_Box]; push_cast
          refine pow_le_pow_left₀ (by positivity) ?_ d
          have hln_ge_n : n ≤ lam * n := Nat.le_mul_of_pos_left n (by omega)
          have : n / 20 ≤ 2 * ((lam * n) / 10) + 1 := by omega
          exact_mod_cast this
        have hκs : (6 / 10 : ℝ) ≤ κ * (1 - s) := by nlinarith [hκ_lo, hs1]
        have hθ_card : (2 : ℝ) ≤ θ * ((translateRegion (0 : Site d) (Box d ((lam * n) / 10))).card : ℝ) :=
          hθ_n.trans (mul_le_mul_of_nonneg_left hcard_ge hθ.le)
        nlinarith [hκs, hθ_card]
      exact absurd h0 (not_le_of_gt (lt_of_le_of_lt h1 hgt1))
    have hne : ({k : ℕ | ∃ ω' : Config _, ω' ≤ ω ∧ ¬ G_big ω' ∧ openCount ω - openCount ω' = k}).Nonempty :=
      ⟨openCount ω, (fun _ => false), (fun _ h => by cases h), hfalse, by unfold openCount; simp⟩
    exact Nat.sInf_mem hne
  choose delCfg hdel_le hdel_not hdel_cnt using hex_del
  -- Define `retained ω v`: `fine v ω` AND no edge of `ctr v + B_n` was deleted in `delCfg ω`.
  let retained (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ_N}) (v : Site d) : Prop :=
    ∃ hv : v ∈ Γ, fine v ω ∧
      ∀ e : {e : LatticeEdge d // e ∈ inducedEdges Λ_N},
        e.1 ∈ inducedEdges (translateRegion (ctr v) (Box d n)) →
        ω e = true → delCfg ω e = true
  let adjRet (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ_N}) (a b : Site d) : Prop :=
    a ∈ Γ ∧ b ∈ Γ ∧ retained ω a ∧ retained ω b ∧
      ∃ j : Fin d, (∀ i, i ≠ j → a i = b i) ∧ (b j - a j).natAbs = 1
  -- `disconn ω (u, v)` means `¬ (retained ω u ∧ retained ω v ∧ EqvGen (adjRet ω) u v)`.
  let disconn (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ_N}) (p : Site d × Site d) : Prop :=
    ¬ (retained ω p.1 ∧ retained ω p.2 ∧ Relation.EqvGen (adjRet ω) p.1 p.2)
  -- Count non-retained centers per configuration.
  have hbad_cnt : ∀ ω, ((Γ.filter fun v => ¬ retained ω v).card : ℝ) ≤
      ((Γ.filter fun v => ¬ fine v ω).card : ℝ) + (85 : ℝ) ^ d * (delDist G_big ω : ℝ) := by
    intro ω
    let delEdges := Finset.univ.filter fun e : {e : LatticeEdge d // e ∈ inducedEdges Λ_N} =>
      ω e = true ∧ delCfg ω e = false
    have hdel_card : delEdges.card = delDist G_big ω := by
      have hsub : Finset.univ.filter (fun e => delCfg ω e = true) ⊆ Finset.univ.filter (fun e => ω e = true) :=
        fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdel_le ω e (Finset.mem_filter.mp he).2⟩
      have hsdiff : Finset.univ.filter (fun e => ω e = true) \ Finset.univ.filter (fun e => delCfg ω e = true) = delEdges := by
        ext e; simp only [delEdges, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        cases delCfg ω e <;> simp
      rw [← hdel_cnt ω]; unfold openCount
      rw [← hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have hsub_bad : Γ.filter (fun v => ¬ retained ω v) ⊆
        Γ.filter (fun v => ¬ fine v ω) ∪
        delEdges.biUnion (fun e => Γ.filter fun v => e.1 ∈ inducedEdges (translateRegion (ctr v) (Box d n))) := by
      intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvΓ, hnr⟩
      by_cases hf : fine v ω
      · apply Finset.mem_union_right
        have hex : ∃ e : {e : LatticeEdge d // e ∈ inducedEdges Λ_N},
            e.1 ∈ inducedEdges (translateRegion (ctr v) (Box d n)) ∧ ω e = true ∧ delCfg ω e = false := by
          by_contra hall; push Not at hall
          exact hnr ⟨hvΓ, hf, fun e he h1 => by cases h2 : delCfg ω e; exact (hall e he h1 h2).elim; rfl⟩
        obtain ⟨e, he, h1, h2⟩ := hex
        exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1, h2⟩,
          Finset.mem_filter.mpr ⟨hvΓ, he⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvΓ, hf⟩)
    have hc : (Γ.filter fun v => ¬ retained ω v).card ≤
        (Γ.filter fun v => ¬ fine v ω).card + delEdges.card * 85 ^ d := by
      calc _ ≤ (Γ.filter (fun v => ¬ fine v ω) ∪
              delEdges.biUnion (fun e => Γ.filter fun v => e.1 ∈ inducedEdges (translateRegion (ctr v) (Box d n)))).card :=
            Finset.card_le_card hsub_bad
        _ ≤ (Γ.filter fun v => ¬ fine v ω).card +
            (delEdges.biUnion fun e => Γ.filter fun v => e.1 ∈ inducedEdges (translateRegion (ctr v) (Box d n))).card :=
            Finset.card_union_le _ _
        _ ≤ (Γ.filter fun v => ¬ fine v ω).card +
            ∑ e ∈ delEdges, (Γ.filter fun v => e.1 ∈ inducedEdges (translateRegion (ctr v) (Box d n))).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ (Γ.filter fun v => ¬ fine v ω).card + ∑ _e ∈ delEdges, 85 ^ d :=
            Nat.add_le_add_left (Finset.sum_le_sum fun e _ => hedge_overlap e.1) _
        _ = (Γ.filter fun v => ¬ fine v ω).card + delEdges.card * 85 ^ d := by
            rw [Finset.sum_const, smul_eq_mul]
    rw [hdel_card] at hc
    have hcr : ((Γ.filter fun v => ¬ retained ω v).card : ℝ) ≤
        ((Γ.filter fun v => ¬ fine v ω).card : ℝ) + (delDist G_big ω : ℝ) * (85 : ℝ) ^ d := by exact_mod_cast hc
    linarith
  -- Expected fraction of disconnected pairs in `Γ × Γ` is `< ε_miss`.
  have hdisc_pair_le : ∀ ω,
      (((Γ.product Γ).filter fun p => disconn ω p).card : ℝ) ≤
      (d : ℝ) * ((2 * L_g + 1 : ℕ) : ℝ) ^ (d + 1) * ((Γ.filter fun v => ¬ retained ω v).card : ℝ) := by
    intro ω
    have hsub : (Γ.product Γ).filter (fun p => disconn ω p) ⊆
        (Γ.filter fun w => ¬ retained ω w).biUnion (fun w =>
          (Γ.product Γ).filter fun p => @Decidable.decide (onCoordPath p.1 p.2 w) (Classical.propDecidable _)) := by
      intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpΓ, hnd⟩
      rcases Finset.mem_product.mp hpΓ with ⟨hu, hv⟩
      by_contra hnone; simp only [Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and] at hnone
      have hall_ret : ∀ w ∈ Γ, onCoordPath p.1 p.2 w → retained ω w := fun w hw hon => by
        by_contra hnr; exact hnone w ⟨hw, hnr⟩ hpΓ (@decide_eq_true _ (Classical.propDecidable _) hon)
      have hru : retained ω p.1 := hall_ret p.1 hu ⟨⟨0, hd⟩, fun j hj => absurd hj (Nat.not_lt_zero _),
        fun _ _ => rfl, ⟨min_le_left _ _, le_max_left _ _⟩⟩
      have hrv : retained ω p.2 := hall_ret p.2 hv ⟨⟨d - 1, by omega⟩, fun _ _ => rfl,
        fun j hj => by
          have hj' : d - 1 < j.val := hj
          have hlt : j.val < d := j.isLt
          omega,
        ⟨min_le_right _ _, le_max_right _ _⟩⟩
      exact hnd ⟨hru, hrv, good_chain_of_onCoordPath hu hv (retained ω) hall_ret⟩
    have hc : ((Γ.product Γ).filter fun p => disconn ω p).card ≤
        (Γ.filter fun w => ¬ retained ω w).card * (d * (2 * L_g + 1) ^ (d + 1)) := by
      calc _ ≤ ((Γ.filter fun w => ¬ retained ω w).biUnion _).card := Finset.card_le_card hsub
        _ ≤ ∑ w ∈ Γ.filter (fun w => ¬ retained ω w),
              ((Γ.product Γ).filter fun p => @Decidable.decide (onCoordPath p.1 p.2 w) (Classical.propDecidable _)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ Γ.filter (fun w => ¬ retained ω w), (d * (2 * L_g + 1) ^ (d + 1)) :=
            Finset.sum_le_sum fun w _ => card_onCoordPath_le w
        _ = (Γ.filter fun w => ¬ retained ω w).card * (d * (2 * L_g + 1) ^ (d + 1)) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hcr : (((Γ.product Γ).filter fun p => disconn ω p).card : ℝ) ≤
        ((Γ.filter fun w => ¬ retained ω w).card : ℝ) * ((d : ℝ) * ((2 * L_g + 1 : ℕ) : ℝ) ^ (d + 1)) := by
      exact_mod_cast hc
    linarith
  have hE_fine : (regionGraph Λ_N).fkExpect (wiredPartition Λ_N) t q
        (fun ω => ((Γ.filter fun v => ¬ fine v ω).card : ℝ)) ≤
      (Γ.card : ℝ) * (c₀ * s ^ 2 / (lam : ℝ)) := by
    have hswap : (regionGraph Λ_N).fkExpect (wiredPartition Λ_N) t q
          (fun ω => ((Γ.filter fun v => ¬ fine v ω).card : ℝ)) =
        ∑ v ∈ Γ, (regionGraph Λ_N).fkEventProb (wiredPartition Λ_N) t q (fun ω => ¬ fine v ω) := by
      unfold fkExpect fkEventProb
      have h1 : (∑ ω, (regionGraph Λ_N).fkProb (wiredPartition Λ_N) t q ω * ((Γ.filter fun v => ¬ fine v ω).card : ℝ)) =
          ∑ ω, ∑ v ∈ Γ, if ¬ fine v ω then (regionGraph Λ_N).fkProb (wiredPartition Λ_N) t q ω else 0 :=
        Finset.sum_congr rfl fun ω _ => by
          rw [show ((Γ.filter fun v => ¬ fine v ω).card : ℝ) = ∑ v ∈ Γ, if ¬ fine v ω then (1 : ℝ) else 0 by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]]
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ω _ => by
        by_cases h : fine v ω <;> simp [h]
    rw [hswap]
    calc _ ≤ ∑ _v ∈ Γ, (c₀ * s ^ 2 / (lam : ℝ)) := Finset.sum_le_sum hP_not_fine
      _ = (Γ.card : ℝ) * (c₀ * s ^ 2 / (lam : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  let ε_miss : ℝ := s / (8 * (20 : ℝ) ^ d)
  have hε_lt1 : ε_miss < 1 := by
    dsimp only [ε_miss]; rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (20 : ℝ) ^ d := one_le_pow₀ (by norm_num); linarith
  have hE_disconn : (regionGraph Λ_N).fkExpect (wiredPartition Λ_N) t q
        (fun ω => (((Γ.product Γ).filter fun p => disconn ω p).card : ℝ)) <
      ε_miss * (Γ.card : ℝ) ^ 2 := by
    have h1 : (regionGraph Λ_N).fkExpect (wiredPartition Λ_N) t q
          (fun ω => (((Γ.product Γ).filter fun p => disconn ω p).card : ℝ)) ≤
        (d : ℝ) * ((2 * L_g + 1 : ℕ) : ℝ) ^ (d + 1) *
          ((Γ.card : ℝ) * (c₀ * s ^ 2 / (lam : ℝ)) +
           (85 : ℝ) ^ d * (regionGraph Λ_N).fkExpect (wiredPartition Λ_N) t q (fun ω => (delDist G_big ω : ℝ))) := by
      have hA : (regionGraph Λ_N).fkExpect (wiredPartition Λ_N) t q
            (fun ω => (((Γ.product Γ).filter fun p => disconn ω p).card : ℝ)) ≤
          (d : ℝ) * ((2 * L_g + 1 : ℕ) : ℝ) ^ (d + 1) *
            (regionGraph Λ_N).fkExpect (wiredPartition Λ_N) t q (fun ω => ((Γ.filter fun v => ¬ retained ω v).card : ℝ)) := by
        unfold fkExpect; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ω _ => ?_
        have hnn := (regionGraph Λ_N).fkProb_nonneg (wiredPartition Λ_N) ht0.le ht1.le hq0 ω
        have hd_p := hdisc_pair_le ω; nlinarith
      have hB : (regionGraph Λ_N).fkExpect (wiredPartition Λ_N) t q
            (fun ω => ((Γ.filter fun v => ¬ retained ω v).card : ℝ)) ≤
          (regionGraph Λ_N).fkExpect (wiredPartition Λ_N) t q (fun ω => ((Γ.filter fun v => ¬ fine v ω).card : ℝ)) +
          (85 : ℝ) ^ d * (regionGraph Λ_N).fkExpect (wiredPartition Λ_N) t q (fun ω => (delDist G_big ω : ℝ)) := by
        unfold fkExpect; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ω _ => ?_
        have hnn := (regionGraph Λ_N).fkProb_nonneg (wiredPartition Λ_N) ht0.le ht1.le hq0 ω
        have hb := hbad_cnt ω; nlinarith
      exact hA.trans (mul_le_mul_of_nonneg_left (hB.trans (add_le_add hE_fine le_rfl)) (by positivity))
    have hpow_split : ((2 * L_g + 1 : ℕ) : ℝ) ^ (d + 1) = (Γ.card : ℝ) * ((2 * L_g + 1 : ℕ) : ℝ) := by
      rw [hΓ_card, pow_succ]; push_cast; ring
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (show 0 < lam by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h2L_le : ((2 * L_g + 1 : ℕ) : ℝ) ≤ 75 * (lam : ℝ) := by exact_mod_cast h2Lg1_hi
    have hΓ_lb : (lam : ℝ) ^ d ≤ (Γ.card : ℝ) := by
      rw [hΓ_card]; push_cast; refine pow_le_pow_left₀ hlam_pos.le ?_ d
      exact_mod_cast (by omega : lam ≤ 2 * L_g + 1)
    have hs2_le : s ^ 2 ≤ s := by nlinarith [hs0, hs1]
    have hterm1 : (d : ℝ) * ((2 * L_g + 1 : ℕ) : ℝ) * (c₀ * s ^ 2 / (lam : ℝ)) ≤ (ε_miss / 2) := by
      have hc0_eq : (d : ℝ) * (75 * (lam : ℝ)) * (c₀ * s ^ 2 / (lam : ℝ)) =
          s ^ 2 / (2 * 8 * (20 : ℝ) ^ d) := by
        dsimp only [c₀]; field_simp [hd_pos.ne', hlam_pos.ne']
      have h1' : (d : ℝ) * ((2 * L_g + 1 : ℕ) : ℝ) * (c₀ * s ^ 2 / (lam : ℝ)) ≤
          s ^ 2 / (2 * 8 * (20 : ℝ) ^ d) := by
        rw [← hc0_eq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2L_le hd_pos.le) (by positivity)
      exact h1'.trans (by dsimp only [ε_miss]; exact (div_le_div_of_nonneg_right hs2_le (by positivity)).trans_eq (by ring))
    have hterm2 : (d : ℝ) * ((2 * L_g + 1 : ℕ) : ℝ) * (85 : ℝ) ^ d * (c₁ * s ^ 2 * (lam : ℝ) ^ (d - 1)) / (Γ.card : ℝ) ≤
        (ε_miss / 2) := by
      rw [div_le_iff₀ hΓ_pos]
      have hpow_l : (lam : ℝ) * (lam : ℝ) ^ (d - 1) = (lam : ℝ) ^ d := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
      have hc1_eq : (d : ℝ) * (75 * (lam : ℝ)) * (85 : ℝ) ^ d * (c₁ * s ^ 2 * (lam : ℝ) ^ (d - 1)) =
          (s ^ 2 / (2 * 8 * (20 : ℝ) ^ d)) * (lam : ℝ) ^ d := by
        dsimp only [c₁]; field_simp [hd_pos.ne']; rw [← hpow_l]
      calc (d : ℝ) * ((2 * L_g + 1 : ℕ) : ℝ) * (85 : ℝ) ^ d * (c₁ * s ^ 2 * (lam : ℝ) ^ (d - 1))
          ≤ (d : ℝ) * (75 * (lam : ℝ)) * (85 : ℝ) ^ d * (c₁ * s ^ 2 * (lam : ℝ) ^ (d - 1)) := by gcongr
        _ = (s ^ 2 / (2 * 8 * (20 : ℝ) ^ d)) * (lam : ℝ) ^ d := hc1_eq
        _ ≤ (ε_miss / 2) * (lam : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right (by dsimp only [ε_miss]; exact (div_le_div_of_nonneg_right hs2_le (by positivity)).trans_eq (by ring)) (by positivity)
        _ ≤ (ε_miss / 2) * (Γ.card : ℝ) := mul_le_mul_of_nonneg_left hΓ_lb (by dsimp only [ε_miss]; positivity)
    have hlt_del' : (regionGraph Λ_N).fkExpect (wiredPartition Λ_N) t q (fun ω => (delDist G_big ω : ℝ)) <
        c₁ * s ^ 2 * (lam : ℝ) ^ (d - 1) := by convert hlt_del
    have h1_lt : (d : ℝ) * ((2 * L_g + 1 : ℕ) : ℝ) ^ (d + 1) *
          ((Γ.card : ℝ) * (c₀ * s ^ 2 / (lam : ℝ)) +
           (85 : ℝ) ^ d * (regionGraph Λ_N).fkExpect (wiredPartition Λ_N) t q (fun ω => (delDist G_big ω : ℝ))) <
        (d : ℝ) * ((2 * L_g + 1 : ℕ) : ℝ) ^ (d + 1) *
          ((Γ.card : ℝ) * (c₀ * s ^ 2 / (lam : ℝ)) +
           (85 : ℝ) ^ d * (c₁ * s ^ 2 * (lam : ℝ) ^ (d - 1))) := by
      have hpos_coeff : 0 < (d : ℝ) * ((2 * L_g + 1 : ℕ) : ℝ) ^ (d + 1) := by positivity
      have hpos_85 : (0 : ℝ) < (85 : ℝ) ^ d := by positivity
      have hmul : (85 : ℝ) ^ d * (regionGraph Λ_N).fkExpect (wiredPartition Λ_N) t q (fun ω => (delDist G_big ω : ℝ)) <
          (85 : ℝ) ^ d * (c₁ * s ^ 2 * (lam : ℝ) ^ (d - 1)) :=
        mul_lt_mul_of_pos_left hlt_del' hpos_85
      exact mul_lt_mul_of_pos_left (add_lt_add_right hmul _) hpos_coeff
    have hrew : (d : ℝ) * ((2 * L_g + 1 : ℕ) : ℝ) ^ (d + 1) *
          ((Γ.card : ℝ) * (c₀ * s ^ 2 / (lam : ℝ)) +
           (85 : ℝ) ^ d * (c₁ * s ^ 2 * (lam : ℝ) ^ (d - 1))) =
        ((d : ℝ) * ((2 * L_g + 1 : ℕ) : ℝ) * (c₀ * s ^ 2 / (lam : ℝ)) +
         (d : ℝ) * ((2 * L_g + 1 : ℕ) : ℝ) * (85 : ℝ) ^ d * (c₁ * s ^ 2 * (lam : ℝ) ^ (d - 1)) / (Γ.card : ℝ)) *
        (Γ.card : ℝ) ^ 2 := by
      rw [hpow_split]; field_simp [hΓ_pos.ne']
    rw [hrew] at h1_lt
    exact lt_of_le_of_lt h1 (h1_lt.trans_le (mul_le_mul_of_nonneg_right (by linarith [hterm1, hterm2]) (by positivity)))
  -- Pick `ω` and `u0 ∈ Γ` with `< ε_miss * |Γ|` disconnected partners (so `u0` is retained!).
  have hex_ω : ∃ ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ_N},
      (((Γ.product Γ).filter fun p => disconn ω p).card : ℝ) < ε_miss * (Γ.card : ℝ) ^ 2 := by
    by_contra hall
    have hall' : ∀ ω, ε_miss * (Γ.card : ℝ) ^ 2 ≤ (((Γ.product Γ).filter fun p => disconn ω p).card : ℝ) :=
      fun ω => not_lt.mp fun h => hall ⟨ω, h⟩
    have hge : ε_miss * (Γ.card : ℝ) ^ 2 ≤
        (regionGraph Λ_N).fkExpect (wiredPartition Λ_N) t q
          (fun ω => (((Γ.product Γ).filter fun p => disconn ω p).card : ℝ)) := by
      unfold fkExpect
      calc ε_miss * (Γ.card : ℝ) ^ 2
          = ∑ ω, (regionGraph Λ_N).fkProb (wiredPartition Λ_N) t q ω * (ε_miss * (Γ.card : ℝ) ^ 2) := by
            rw [← Finset.sum_mul, (regionGraph Λ_N).sum_fkProb_eq_one (wiredPartition Λ_N) ht0.le ht1.le hq0, one_mul]
        _ ≤ ∑ ω, (regionGraph Λ_N).fkProb (wiredPartition Λ_N) t q ω * (((Γ.product Γ).filter fun p => disconn ω p).card : ℝ) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hall' ω) ((regionGraph Λ_N).fkProb_nonneg (wiredPartition Λ_N) ht0.le ht1.le hq0 ω)
    linarith
  obtain ⟨ω, hω_disconn⟩ := hex_ω
  have hex_u0 : ∃ u0 ∈ Γ, retained ω u0 ∧
      ((Γ.filter fun v => disconn ω (u0, v)).card : ℝ) ≤ ε_miss * (Γ.card : ℝ) := by
    have hsum : ∑ u ∈ Γ, ((Γ.filter fun v => disconn ω (u, v)).card : ℝ) =
        (((Γ.product Γ).filter fun p => disconn ω p).card : ℝ) := by
      have : ∀ u ∈ Γ, ((Γ.filter fun v => disconn ω (u, v)).card : ℝ) =
          ∑ v ∈ Γ, if disconn ω (u, v) then (1 : ℝ) else 0 := fun u _ => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl this, ← Finset.sum_product']
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    have hlt_avg : ∑ u ∈ Γ, ((Γ.filter fun v => disconn ω (u, v)).card : ℝ) <
        ∑ _u ∈ Γ, (ε_miss * (Γ.card : ℝ)) := by
      rw [hsum, Finset.sum_const, nsmul_eq_mul]; linarith
    obtain ⟨u0, hu0, hle⟩ : ∃ u0 ∈ Γ, ((Γ.filter fun v => disconn ω (u0, v)).card : ℝ) < ε_miss * (Γ.card : ℝ) := by
      by_contra hall
      have hall' : ∀ u ∈ Γ, ε_miss * (Γ.card : ℝ) ≤ ((Γ.filter fun v => disconn ω (u, v)).card : ℝ) :=
        fun u hu => not_lt.mp fun h => hall ⟨u, hu, h⟩
      linarith [Finset.sum_le_sum hall']
    have hret_u0 : retained ω u0 := by
      by_contra hnr
      have hall_d : Γ.filter (fun v => disconn ω (u0, v)) = Γ := by
        ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.1, fun hv => ⟨hv, fun h => hnr h.1⟩⟩
      rw [hall_d] at hle; nlinarith [hε_lt1, hΓ_pos]
    exact ⟨u0, hu0, hret_u0, hle.le⟩
  obtain ⟨u0, hu0_Γ, hret_u0, hu0_miss⟩ := hex_u0
  -- All retained centers in `EqvGen (adjRet ω) u0` share a SINGLE component of `root0` in `Λ_big` under `ω' = delCfg ω`!
  let ω' := delCfg ω
  have hret_seed : ∀ v (hv : retained ω v),
      seedEventAt n κ θ (ctr v) (hsub_n_N v hv.1) ω' := by
    intro v hv; obtain ⟨hvΓ, ⟨_, hseed_v, _⟩, huntouch⟩ := hv
    obtain ⟨rv, hrv⟩ := hseed_v
    refine ⟨rv, fun c r' htb => (hrv c r' htb).trans ?_⟩
    refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
    rcases Finset.mem_filter.mp hx with ⟨hxb, hxn, hcr⟩
    refine Finset.mem_filter.mpr ⟨hxb, hxn, ?_⟩
    have hsame : ∀ e : {e : LatticeEdge d // e ∈ inducedEdges (translateRegion (ctr v) (Box d n))},
        resRegionCfg (hsub_n_N v hvΓ) ω e = true → resRegionCfg (hsub_n_N v hvΓ) ω' e = true :=
      fun e he => huntouch ⟨e.1, by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_n_N v hvΓ h1, h2⟩, hsub_n_N v hvΓ hd'⟩⟩ e.2 he
    exact connRel_mono_cfg _ freePartition hsame hcr
  have hret_cap : ∀ v (hv : retained ω v), armCapEventAt n R θ (ctr v) (hsub_nR_N v hv.1) ω' :=
    fun v hv c' r' htb' => le_trans (Nat.cast_le.mpr (Finset.card_le_card fun x hx => by
      rcases Finset.mem_filter.mp hx with ⟨hxb, hxa⟩; simp only [decide_eq_true_eq] at hxa
      obtain ⟨hxR, harm⟩ := hxa
      exact Finset.mem_filter.mpr ⟨hxb, @decide_eq_true _ (Classical.propDecidable _) ⟨hxR, hasArmAt_inc x x R hxR ω' ω (hdel_le ω) harm⟩⟩))
      (hv.2.1.2.2 c' r' htb')
  let root0 : {x : Site d // x ∈ Λ_big} :=
    let r0 := (hret_seed u0 hret_u0).choose
    ⟨r0.1, hsub_n_big u0 hu0_Γ r0.2⟩
  have hcomp_share : ∀ v (hv : retained ω v), Relation.EqvGen (adjRet ω) u0 v →
      let rv := (hret_seed v hv).choose
      (regionGraph Λ_big).connRel freePartition (resRegionCfg (Box_subset_Box_lat hln_N) ω')
        root0 ⟨rv.1, hsub_n_big v hv.1 rv.2⟩ := by
    have hret_of_chain : ∀ a b, Relation.EqvGen (adjRet ω) a b → (retained ω a ↔ retained ω b) := by
      intro a b hc; induction hc with
      | rel _ _ hab => exact ⟨fun _ => hab.2.2.2.1, fun _ => hab.2.2.1⟩
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
    have hconn_of_chain : ∀ a b, Relation.EqvGen (adjRet ω) a b →
        ∀ (ha : retained ω a) (hb : retained ω b),
          let ra := (hret_seed a ha).choose
          let rb := (hret_seed b hb).choose
          (regionGraph Λ_big).connRel freePartition (resRegionCfg (Box_subset_Box_lat hln_N) ω')
            ⟨ra.1, hsub_n_big a ha.1 ra.2⟩ ⟨rb.1, hsub_n_big b hb.1 rb.2⟩ := by
      intro a b hc; induction hc with
      | rel x y hab =>
        intro hx hy
        rcases hab with ⟨hxΓ, hyΓ, hrx, hry, hadj⟩
        have hstep_adj : ∀ (rx : {z : Site d // z ∈ translateRegion (ctr x) (Box d n)})
            (ry : {z : Site d // z ∈ translateRegion (ctr y) (Box d n)}),
            (∀ c' r', isTestBall n (c' - ctr x) r' → κ * θ * ((translateRegion c' (Box d r')).card : ℝ) ≤
              (((translateRegion c' (Box d r')).filter fun z =>
                ∃ hz : z ∈ translateRegion (ctr x) (Box d n),
                  (regionGraph (translateRegion (ctr x) (Box d n))).connRel freePartition
                    (resRegionCfg ((translateBox_sub_translateBox (fun _ => by omega)).trans (hsub_nR_N x hxΓ)) ω') rx ⟨z, hz⟩).card : ℝ)) →
            (∀ c' r', isTestBall n (c' - ctr y) r' → κ * θ * ((translateRegion c' (Box d r')).card : ℝ) ≤
              (((translateRegion c' (Box d r')).filter fun z =>
                ∃ hz : z ∈ translateRegion (ctr y) (Box d n),
                  (regionGraph (translateRegion (ctr y) (Box d n))).connRel freePartition
                    (resRegionCfg ((translateBox_sub_translateBox (fun _ => by omega)).trans (hsub_nR_N y hyΓ)) ω') ry ⟨z, hz⟩).card : ℝ)) →
            (regionGraph Λ_big).connRel freePartition (resRegionCfg (Box_subset_Box_lat hln_N) ω')
              ⟨rx.1, hsub_n_big x hxΓ rx.2⟩ ⟨ry.1, hsub_n_big y hyΓ ry.2⟩ := by
          intro rx ry hrx_sp hry_sp
          have htb_y : isTestBall n (ctr y - ctr y) r := by rw [sub_self]; exact htb_self
          have htb_yx : isTestBall n (ctr y - ctr x) r := by
            rcases hadj with ⟨j, hsame, hdiff⟩
            refine htb_adj y x ⟨j, fun i hi => (hsame i hi).symm, ?_⟩
            have : x j - y j = -(y j - x j) := by ring
            rw [this, Int.natAbs_neg]; exact hdiff
          obtain ⟨w, _, hwx, hwy, hcrx, hcry⟩ :=
            overlapping_seed_root_connect hd hn40R hκ_lo hθ (hsub_nR_N x hxΓ) (hsub_nR_N y hyΓ)
              htb_yx htb_y ω' rx hrx_sp ry hry_sp (hret_cap x hx)
          have hbig_x : (regionGraph Λ_big).connRel freePartition (resRegionCfg (Box_subset_Box_lat hln_N) ω')
              ⟨rx.1, hsub_n_big x hxΓ rx.2⟩ ⟨w, hsub_n_big x hxΓ hwx⟩ :=
            connRel_resRegion_mono (hsub_n_big x hxΓ) (resRegionCfg (Box_subset_Box_lat hln_N) ω') hcrx
          have hbig_y : (regionGraph Λ_big).connRel freePartition (resRegionCfg (Box_subset_Box_lat hln_N) ω')
              ⟨ry.1, hsub_n_big y hyΓ ry.2⟩ ⟨w, hsub_n_big y hyΓ hwy⟩ :=
            connRel_resRegion_mono (hsub_n_big y hyΓ) (resRegionCfg (Box_subset_Box_lat hln_N) ω') hcry
          exact Relation.EqvGen.trans _ _ _ hbig_x (Relation.EqvGen.symm _ _ hbig_y)
        exact hstep_adj (hret_seed x hx).choose (hret_seed y hy).choose
          (hret_seed x hx).choose_spec (hret_seed y hy).choose_spec
      | refl _ => intro _ _; exact Relation.EqvGen.refl _
      | symm _ _ _ ih => intro hx hy; exact Relation.EqvGen.symm _ _ (ih hy hx)
      | trans x y z h1 h2 i1 i2 =>
        intro hx hz
        have hy : retained ω y := (hret_of_chain x y h1).mp hx
        exact Relation.EqvGen.trans _ _ _ (i1 hx hy) (i2 hy hz)
    intro v hv hc; exact hconn_of_chain u0 v hc hret_u0 hv
  -- Show `G_big ω'` holds using `root0` — contradicting `hdel_not ω`!
  apply hdel_not ω
  refine ⟨root0, fun c_b r_b htb => ?_⟩
  have hrb_lo : ((lam * n : ℕ) : ℝ) / 20 ≤ (r_b : ℝ) := htb.1
  have hhr_le_rb : h + r ≤ r_b := by
    have : (n : ℝ) / 10 ≤ ((lam * n : ℕ) : ℝ) / 20 := by
      have : (20 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam_big
      push_cast; nlinarith
    exact Nat.cast_le (α := ℝ).mp (by
      have h40 : ((40 * h : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h40h_le
      push_cast at h40
      linarith [show ((h + r : ℕ) : ℝ) ≤ 4 * (h : ℝ) by exact_mod_cast (by omega : h + r ≤ 4 * h)])
  let Kin : Finset (Site d) := Γ.filter fun v => translateRegion (ctr v) (Box d r) ⊆ translateRegion c_b (Box d r_b)
  let Kgood : Finset (Site d) := Kin.filter fun v => ¬ disconn ω (u0, v)
  have hcover : translateRegion c_b (Box d (r_b - (h + r))) ⊆ Kin.biUnion (hGridCube h) := by
    intro x hx
    let v : Site d := fun j => x j / (h : ℤ)
    have hxv : x ∈ hGridCube h v := mem_hGridCube_iff.mpr fun j => by
      have hh_z : (0 : ℤ) < (h : ℤ) := by omega
      have hdm := Int.emod_add_mul_ediv (x j) (h : ℤ)
      have hnn := Int.emod_nonneg (x j) hh_z.ne'
      have hlt := Int.emod_lt_of_pos (x j) hh_z
      dsimp only [v]; constructor <;> nlinarith
    have hsub_ball : translateRegion (ctr v) (Box d r) ⊆ translateRegion c_b (Box d r_b) := by
      intro y hy; rw [mem_translateRegion_iff, mem_Box_iff] at hx hy ⊢; intro j
      have h1 := hx j; have h2 := hy j; have h3 := mem_hGridCube_iff.mp hxv j
      simp only [ctr, Pi.sub_apply] at h1 h2 ⊢
      have hmul_comm : (h : ℤ) * v j = v j * (h : ℤ) := mul_comm _ _
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hmul_comm,
        show (h + r : ℤ) ≤ (r_b : ℤ) by exact_mod_cast hhr_le_rb,
        show ((r_b - (h + r) : ℕ) : ℤ) + (h + r : ℤ) = (r_b : ℤ) by exact_mod_cast Nat.sub_add_cancel hhr_le_rb]
    have hv_Γ : v ∈ Γ := mem_Box_iff.mpr fun j => by
      have hc := mem_Box_iff.mp (htb.2.2 (hsub_ball (mem_translateRegion_iff.mpr (show ctr v - ctr v ∈ Box d r by rw [sub_self]; exact zero_mem_Box d r)))) j
      have hh_z : (0 : ℤ) < (h : ℤ) := by omega
      have hdm := Nat.div_add_mod (9 * lam * n) (10 * h)
      have hlt := Nat.mod_lt (9 * lam * n) (by omega : 0 < 10 * h)
      have h10 : 9 * lam * n / 10 < (L_g + 1) * h := by
        have h1 : 9 * lam * n < (L_g + 1) * (10 * h) := by
          dsimp only [L_g]; nlinarith [hdm, hlt]
        have h2 : 10 * (9 * lam * n / 10) ≤ 9 * lam * n := Nat.mul_div_le _ 10
        nlinarith [h1, h2]
      have hbound : (-(9 * lam * n / 10 : ℕ) : ℤ) ≤ (h : ℤ) * v j ∧ (h : ℤ) * v j ≤ ((9 * lam * n / 10 : ℕ) : ℤ) := by
        simpa [ctr, mul_assoc] using hc
      have h10z : ((9 * lam * n / 10 : ℕ) : ℤ) < ((L_g : ℤ) + 1) * (h : ℤ) := by exact_mod_cast h10
      constructor <;> nlinarith [hbound.1, hbound.2, h10z, hh_z]
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hv_Γ, hsub_ball⟩, hxv⟩
  let GoodSites := (translateRegion c_b (Box d r_b)).filter fun x =>
    ∃ hx : x ∈ Λ_big, (regionGraph Λ_big).connRel freePartition (resRegionCfg (Box_subset_Box_lat hln_N) ω') root0 ⟨x, hx⟩
  have hsum_sites : ∑ v ∈ Kgood, κ * θ * ((Box d r).card : ℝ) ≤ (5 : ℝ) ^ d * (GoodSites.card : ℝ) := by
    have hpt_sum : ∑ v ∈ Kgood, (((translateRegion (ctr v) (Box d r)).filter fun x =>
        ∃ hx : x ∈ Λ_big, (regionGraph Λ_big).connRel freePartition (resRegionCfg (Box_subset_Box_lat hln_N) ω') root0 ⟨x, hx⟩).card : ℝ) ≤
        (5 : ℝ) ^ d * (GoodSites.card : ℝ) := by
      have hswap : ∑ v ∈ Kgood, ((translateRegion (ctr v) (Box d r)).filter fun x =>
            ∃ hx : x ∈ Λ_big, (regionGraph Λ_big).connRel freePartition (resRegionCfg (Box_subset_Box_lat (by omega)) ω') root0 ⟨x, hx⟩).card =
          ∑ x ∈ GoodSites, (Kgood.filter fun v => x ∈ translateRegion (ctr v) (Box d r)).card := by
        calc _ = ∑ v ∈ Kgood, ∑ x ∈ GoodSites, if x ∈ translateRegion (ctr v) (Box d r) then 1 else 0 :=
              Finset.sum_congr rfl fun v hv => by
                have hsub_v := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
                have heq : (translateRegion (ctr v) (Box d r)).filter (fun x =>
                    ∃ hx : x ∈ Λ_big, (regionGraph Λ_big).connRel freePartition (resRegionCfg (Box_subset_Box_lat (by omega)) ω') root0 ⟨x, hx⟩) =
                    GoodSites.filter (fun x => x ∈ translateRegion (ctr v) (Box d r)) := by
                  ext x; simp only [GoodSites, Finset.mem_filter]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hsub_v h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
                rw [heq, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ x ∈ GoodSites, ∑ v ∈ Kgood, if x ∈ translateRegion (ctr v) (Box d r) then 1 else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hov : ∀ x : Site d, (Kgood.filter fun v => x ∈ translateRegion (ctr v) (Box d r)).card ≤ 5 ^ d := fun x => by
        let lo (j : Fin d) : ℤ := (x j - (r : ℤ) + (h : ℤ) - 1) / (h : ℤ)
        have hsub_x : Kgood.filter (fun v => x ∈ translateRegion (ctr v) (Box d r)) ⊆
            ((Finset.univ : Finset (Fin d)).pi (fun j => Finset.Ico (lo j) (lo j + 5))).image
              (fun f j => f j (Finset.mem_univ j)) := by
          intro v hv; have hmem := mem_Box_iff.mp (mem_translateRegion_iff.mp (Finset.mem_filter.mp hv).2)
          refine Finset.mem_image.mpr ⟨fun j _ => v j, Finset.mem_pi.mpr fun j _ => Finset.mem_Ico.mpr ?_, rfl⟩
          have hj := hmem j; simp only [ctr, Pi.sub_apply] at hj
          have hh_z : (0 : ℤ) < (h : ℤ) := by omega
          have hdm := Int.emod_add_mul_ediv (x j - (r : ℤ) + (h : ℤ) - 1) (h : ℤ)
          have hnn := Int.emod_nonneg (x j - (r : ℤ) + (h : ℤ) - 1) hh_z.ne'
          have hlt := Int.emod_lt_of_pos (x j - (r : ℤ) + (h : ℤ) - 1) hh_z
          have h2r : (2 * r : ℤ) < 5 * (h : ℤ) := by exact_mod_cast (by omega : 2 * r < 5 * h)
          dsimp only [lo]; constructor <;> nlinarith
        have hinj : Set.InjOn (fun (f : ∀ j ∈ (Finset.univ : Finset (Fin d)), ℤ) (j : Fin d) => f j (Finset.mem_univ j)) Set.univ :=
          fun _ _ _ _ hfg => by funext j hj; exact congrFun hfg j
        refine (Finset.card_le_card hsub_x).trans_eq ?_
        rw [Finset.card_image_of_injOn (hinj.mono (Set.subset_univ _)), Finset.card_pi]
        simp [Int.card_Ico, show ∀ j : Fin d, (lo j + 5 - lo j).toNat = 5 by intro j; omega]
      have hnat : ∑ v ∈ Kgood, ((translateRegion (ctr v) (Box d r)).filter fun x =>
            ∃ hx : x ∈ Λ_big, (regionGraph Λ_big).connRel freePartition (resRegionCfg (Box_subset_Box_lat hln_N) ω') root0 ⟨x, hx⟩).card ≤
          5 ^ d * GoodSites.card := by
        rw [hswap]; calc _ ≤ ∑ _x ∈ GoodSites, 5 ^ d := Finset.sum_le_sum fun x _ => hov x
          _ = 5 ^ d * GoodSites.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact_mod_cast hnat
    refine le_trans (Finset.sum_le_sum fun v hv => ?_) hpt_sum
    have hnd := (Finset.mem_filter.mp hv).2; dsimp only [disconn] at hnd; push Not at hnd
    obtain ⟨_, hrv, hchain⟩ := hnd
    have hlb := (hret_seed v hrv).choose_spec (ctr v) r (by rw [sub_self]; exact htb_self)
    rw [card_translateRegion] at hlb
    refine hlb.trans (Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_))
    rcases Finset.mem_filter.mp hx with ⟨hxb, hxn, hcr⟩
    exact Finset.mem_filter.mpr ⟨hxb, hsub_n_big v hrv.1 hxn,
      Relation.EqvGen.trans _ _ _ (hcomp_share v hrv hchain)
        (connRel_resRegion_mono (hsub_n_big v hrv.1) (resRegionCfg (Box_subset_Box_lat hln_N) ω') hcr)⟩
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_sites
  have hKgood_lb : (1 - 3 * s / 8) * ((translateRegion c_b (Box d r_b)).card : ℝ) / ((h : ℝ) ^ d) ≤ (Kgood.card : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (↑Kin : Set (Site d)) (hGridCube h) :=
      fun _ _ _ _ hne => hGridCube_disjoint (by omega) hne
    have hKin_lb : ((translateRegion c_b (Box d (r_b - (h + r)))).card : ℝ) ≤ (Kin.card : ℝ) * (h : ℝ) ^ d := by
      have hc := Finset.card_le_card hcover
      rw [Finset.card_biUnion hdisj] at hc
      simp_rw [card_hGridCube] at hc
      rw [Finset.sum_const, smul_eq_mul] at hc
      exact_mod_cast hc
    have hvol_in : (1 - s / 4) * ((translateRegion c_b (Box d r_b)).card : ℝ) ≤
        ((translateRegion c_b (Box d (r_b - (h + r)))).card : ℝ) := by
      rw [card_translateRegion, card_Box, card_translateRegion, card_Box]
      push_cast; rw [Nat.cast_sub hhr_le_rb]; push_cast
      have ht_le : 2 * ((h : ℝ) + (r : ℝ)) / (2 * (r_b : ℝ) + 1) ≤ 4 / (lam : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast (show 0 < lam by omega))]
        have h40 : ((40 * h : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h40h_le
        push_cast at h40
        have h1 : 4 * (h : ℝ) ≤ (n : ℝ) / 10 := by linarith
        have h2 : (h : ℝ) + (r : ℝ) ≤ 4 * (h : ℝ) := by exact_mod_cast (by omega : h + r ≤ 4 * h)
        have h3 : (lam : ℝ) * (n : ℝ) / 20 ≤ (r_b : ℝ) := by push_cast at hrb_lo; exact hrb_lo
        nlinarith
      have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (show 0 < lam by omega)
      have hdt : (d : ℝ) * (2 * ((h : ℝ) + (r : ℝ)) / (2 * (r_b : ℝ) + 1)) ≤ s / 4 := by
        have h16 := (div_le_iff₀ hs0).mp hlam_s
        have h4d : 4 * (d : ℝ) / (lam : ℝ) ≤ s / 4 := by rw [div_le_div_iff₀ hlam_pos (by norm_num)]; linarith
        exact (mul_le_mul_of_nonneg_left ht_le (Nat.cast_nonneg d)).trans (by
          rw [show (d : ℝ) * (4 / (lam : ℝ)) = 4 * (d : ℝ) / (lam : ℝ) by ring]; exact h4d)
      have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 * ((h : ℝ) + (r : ℝ)) / (2 * (r_b : ℝ) + 1)) by
        have : 2 * ((h : ℝ) + (r : ℝ)) / (2 * (r_b : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 2 * (h + r) ≤ 2 * r_b + 1))
        linarith) d
      have hsub_p : 1 - s / 4 ≤ (1 - 2 * ((h : ℝ) + (r : ℝ)) / (2 * (r_b : ℝ) + 1)) ^ d := by
        simp only [sub_eq_add_neg] at hbern ⊢; linarith
      calc (1 - s / 4) * (2 * (r_b : ℝ) + 1) ^ d
          ≤ (1 - 2 * ((h : ℝ) + (r : ℝ)) / (2 * (r_b : ℝ) + 1)) ^ d * (2 * (r_b : ℝ) + 1) ^ d :=
            mul_le_mul_of_nonneg_right hsub_p (by positivity)
        _ = ((1 - 2 * ((h : ℝ) + (r : ℝ)) / (2 * (r_b : ℝ) + 1)) * (2 * (r_b : ℝ) + 1)) ^ d := (mul_pow _ _ d).symm
        _ = (2 * ((r_b : ℝ) - ((h : ℝ) + (r : ℝ))) + 1) ^ d := by
            congr 1; field_simp [show (2 * (r_b : ℝ) + 1) ≠ 0 by positivity]; ring
    have hloss_b : ε_miss * (Γ.card : ℝ) * (h : ℝ) ^ d ≤ (s / 8) * ((translateRegion c_b (Box d r_b)).card : ℝ) := by
      have hΓh : (Γ.card : ℝ) * (h : ℝ) ^ d ≤ (2 : ℝ) ^ d * ((lam : ℝ) * (n : ℝ)) ^ d := by
        rw [hΓ_card]; push_cast; rw [← mul_pow, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ d
        have : (2 * L_g + 1) * h ≤ 2 * (lam * n) := by nlinarith [hLg_h_le, hlam_big]
        exact_mod_cast this
      have hb_lb : ((lam : ℝ) * (n : ℝ)) ^ d ≤ (10 : ℝ) ^ d * ((translateRegion c_b (Box d r_b)).card : ℝ) := by
        rw [card_translateRegion, card_Box]; push_cast; rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ d
        push_cast at hrb_lo; linarith
      have hpow20 : (2 : ℝ) ^ d * (10 : ℝ) ^ d = (20 : ℝ) ^ d := by rw [← mul_pow]; norm_num
      have hΓh_b : (Γ.card : ℝ) * (h : ℝ) ^ d ≤ (20 : ℝ) ^ d * ((translateRegion c_b (Box d r_b)).card : ℝ) :=
        calc (Γ.card : ℝ) * (h : ℝ) ^ d
            ≤ (2 : ℝ) ^ d * ((lam : ℝ) * (n : ℝ)) ^ d := hΓh
          _ ≤ (2 : ℝ) ^ d * ((10 : ℝ) ^ d * ((translateRegion c_b (Box d r_b)).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hb_lb (by positivity)
          _ = (20 : ℝ) ^ d * ((translateRegion c_b (Box d r_b)).card : ℝ) := by rw [← mul_assoc, hpow20]
      have hε_eq : ε_miss * (20 : ℝ) ^ d = s / 8 := by dsimp only [ε_miss]; field_simp
      calc ε_miss * (Γ.card : ℝ) * (h : ℝ) ^ d
          = ε_miss * ((Γ.card : ℝ) * (h : ℝ) ^ d) := by ring
        _ ≤ ε_miss * ((20 : ℝ) ^ d * ((translateRegion c_b (Box d r_b)).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hΓh_b (by dsimp only [ε_miss]; positivity)
        _ = (ε_miss * (20 : ℝ) ^ d) * ((translateRegion c_b (Box d r_b)).card : ℝ) := by ring
        _ = (s / 8) * ((translateRegion c_b (Box d r_b)).card : ℝ) := by rw [hε_eq]
    have hdiff_K : (Kin.card : ℝ) ≤ (Kgood.card : ℝ) + ((Γ.filter fun v => disconn ω (u0, v)).card : ℝ) := by
      have hsub : Kin ⊆ Kgood ∪ Γ.filter (fun v => disconn ω (u0, v)) := fun v hv => by
        by_cases hd' : disconn ω (u0, v)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, hd'⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hd'⟩)
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hKin_lb, hvol_in, hloss_b, hdiff_K, hu0_miss, show (0 : ℝ) ≤ (h : ℝ) ^ d by positivity]
  have hBr_lb : (1 - 11 * s / 20) * (5 : ℝ) ^ d * (h : ℝ) ^ d ≤ ((Box d r).card : ℝ) := by
    rw [card_Box]; push_cast
    have h1 : (5 * (h : ℝ) - 1) ^ d ≤ (2 * (r : ℝ) + 1) ^ d :=
      pow_le_pow_left₀ (by linarith [show (1 : ℝ) ≤ 5 * (h : ℝ) by exact_mod_cast (by omega : 1 ≤ 5 * h)])
        (by
          have h1' : ((5 * h - 1 : ℕ) : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h5h_le
          rw [Nat.cast_sub (by omega : 1 ≤ 5 * h)] at h1'; push_cast at h1'; linarith) d
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (5 * (h : ℝ))) by
      have : 1 / (5 * (h : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 ≤ 5 * h))
      linarith) d
    have hdh : (d : ℝ) * (1 / (5 * (h : ℝ))) ≤ 11 * s / 20 := by
      have hn16 := (div_le_iff₀ hs0).mp hn_s
      have hn41 : (25 : ℝ) * (n : ℝ) ≤ 1039 * (h : ℝ) := by exact_mod_cast hn_le_41h
      have hpos : (0 : ℝ) < 5 * (h : ℝ) := by positivity
      rw [show (d : ℝ) * (1 / (5 * (h : ℝ))) = (d : ℝ) / (5 * (h : ℝ)) by ring, div_le_div_iff₀ hpos (by norm_num)]
      nlinarith [hn16, hn41, hs0]
    have hsub_p : 1 - 11 * s / 20 ≤ (1 - 1 / (5 * (h : ℝ))) ^ d := by
      simp only [sub_eq_add_neg] at hbern ⊢; linarith
    calc (1 - 11 * s / 20) * (5 : ℝ) ^ d * (h : ℝ) ^ d
        ≤ (1 - 1 / (5 * (h : ℝ))) ^ d * (5 * (h : ℝ)) ^ d := by
          rw [mul_pow]; nlinarith [hsub_p, show (0 : ℝ) ≤ (5 : ℝ) ^ d * (h : ℝ) ^ d by positivity]
      _ = ((1 - 1 / (5 * (h : ℝ))) * (5 * (h : ℝ))) ^ d := (mul_pow _ _ d).symm
      _ = (5 * (h : ℝ) - 1) ^ d := by congr 1; field_simp [show (5 * (h : ℝ)) ≠ 0 by positivity]
      _ ≤ (2 * (r : ℝ) + 1) ^ d := h1
  have hprod_lb : (1 - s) * ((5 : ℝ) ^ d * ((translateRegion c_b (Box d r_b)).card : ℝ)) ≤
      (Kgood.card : ℝ) * ((Box d r).card : ℝ) := by
    have hh_pos : (0 : ℝ) < (h : ℝ) ^ d := by positivity
    have hbr_nn : 0 ≤ (1 - 11 * s / 20) * (5 : ℝ) ^ d * (h : ℝ) ^ d :=
      mul_nonneg (mul_nonneg (by linarith [hs1]) (by positivity)) (by positivity)
    have h1 := mul_le_mul hKgood_lb hBr_lb hbr_nn (Nat.cast_nonneg _)
    have hsimp : ((1 - 3 * s / 8) * ((translateRegion c_b (Box d r_b)).card : ℝ) / (h : ℝ) ^ d) *
        ((1 - 11 * s / 20) * (5 : ℝ) ^ d * (h : ℝ) ^ d) =
        (1 - 3 * s / 8) * (1 - 11 * s / 20) * ((5 : ℝ) ^ d * ((translateRegion c_b (Box d r_b)).card : ℝ)) := by
      field_simp [hh_pos.ne']
    have hs_prod : 1 - s ≤ (1 - 3 * s / 8) * (1 - 11 * s / 20) := by nlinarith [hs0, hs1]
    nlinarith [h1, hsimp, hs_prod, show (0 : ℝ) ≤ (5 : ℝ) ^ d * ((translateRegion c_b (Box d r_b)).card : ℝ) by positivity]
  have hκθ_nn : 0 ≤ κ * θ := by positivity
  have h5_pos : (0 : ℝ) < (5 : ℝ) ^ d := by positivity
  have hfin : (5 : ℝ) ^ d * (κ * (1 - s) * θ * ((translateRegion c_b (Box d r_b)).card : ℝ)) ≤
      (5 : ℝ) ^ d * (GoodSites.card : ℝ) :=
    calc (5 : ℝ) ^ d * (κ * (1 - s) * θ * ((translateRegion c_b (Box d r_b)).card : ℝ))
        = (κ * θ) * ((1 - s) * ((5 : ℝ) ^ d * ((translateRegion c_b (Box d r_b)).card : ℝ))) := by ring
      _ ≤ (κ * θ) * ((Kgood.card : ℝ) * ((Box d r).card : ℝ)) := mul_le_mul_of_nonneg_left hprod_lb hκθ_nn
      _ = (Kgood.card : ℝ) * (κ * θ * ((Box d r).card : ℝ)) := by ring
      _ ≤ (5 : ℝ) ^ d * (GoodSites.card : ℝ) := hsum_sites
  exact le_of_mul_le_mul_left hfin h5_pos

end FkSlab
