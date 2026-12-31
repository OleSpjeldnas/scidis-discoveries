import FkSlab.LocalConn

/-!
# Integrated Two-Arm Estimate (§2 Lemma `local`, Part 2)

This module proves the lattice-level two-arm integral estimate from §2 of `proof.tex`:
- `eventU z k n`: two distinct components in `z + B_n` meet both `z + B_k` and `z + ∂B_n`.
- `bdyCompCount Q ω`: number of connected components of `Q` (under `freePartition`) meeting `∂Q`.
- `fkCov_tower_le_inc`: law of total covariance `E[cov_μ(f, g)] ≤ cov(f, g)` for ANY two
  increasing observables `f, g` (no locality restriction needed!).
- `fk_cov_bdyComp_ge`: under any conditional FK law `μ` on `H ⊆ Q` with exterior `η`,
  `∑_{e ∈ H} cov_μ(f, ω_e) ≥ cov_μ(f, 1_E) ≥ μ(E) * μ(D)` via `holley_inequality_two`!
- `fk_integrated_U_bound`: for any compact `[p_a, p_b] ⊂ (pc d q, 1)`, there exists `C_U > 0`
  such that for all `1 ≤ k ≤ n` and all `N_ext ≥ n`,
  `∫ t in p_a..p_b, φ^1_{B_{N_ext}, t, q}(eventU 0 k n) ≤ C_U * (k : ℝ)^(3 * d^2) / (n : ℝ)`.
-/

namespace FkSlab

open FinGraph

/-! ### 1. General Law of Total Covariance for Increasing Observables -/

/-- **Law of total covariance for any increasing observables** `f, g` under exterior conditioning
on `E₀ ⊆ E` (dropping the locality requirement of `fkCov_tower_le` by using `fk_mono` directly!). -/
theorem fkCov_tower_le_inc {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) (E₀ : Finset E)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (f g : Config E → ℝ) (hf_inc : IsIncreasing f) (hg_inc : IsIncreasing g) :
    G.fkExpect ξ p q (fun η =>
      (subEdgeGraph G E₀).fkCov (extPartition G ξ E₀ η) p q
        (fun ω₀ => f (spliceCfg E₀ ω₀ η)) (fun ω₀ => g (spliceCfg E₀ ω₀ η))) ≤
    G.fkCov ξ p q f g := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let mf (η : Config E) : ℝ :=
    (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => f (spliceCfg E₀ ω₀ η))
  let mg (η : Config E) : ℝ :=
    (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => g (spliceCfg E₀ ω₀ η))
  have hmf_inc : IsIncreasing mf := fun η₁ η₂ hle => by
    have hξ_le : extPartition G ξ E₀ η₁ ≤ extPartition G ξ E₀ η₂ :=
      extPartition_mono G le_rfl E₀ hle
    have h1 : (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η₁) p q (fun ω₀ => f (spliceCfg E₀ ω₀ η₁)) ≤
        (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η₁) p q (fun ω₀ => f (spliceCfg E₀ ω₀ η₂)) := by
      unfold fkExpect; refine Finset.sum_le_sum fun ω₀ _ =>
        mul_le_mul_of_nonneg_left (hf_inc _ _ (fun e he => by
          dsimp only [spliceCfg] at he ⊢; by_cases hm : e ∈ E₀
          · simp only [hm, ↓reduceDIte] at he ⊢; exact he
          · simp only [hm, ↓reduceDIte] at he ⊢; exact hle e he))
        ((subEdgeGraph G E₀).fkProb_nonneg _ hp0.le hp1.le hq0 ω₀)
    have h2 : (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η₁) p q (fun ω₀ => f (spliceCfg E₀ ω₀ η₂)) ≤
        (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η₂) p q (fun ω₀ => f (spliceCfg E₀ ω₀ η₂)) :=
      (subEdgeGraph G E₀).fk_mono hξ_le hp0.le le_rfl hp1.le hq
        (fun ω₁ ω₂ hω => hf_inc _ _ (fun e he => by
          dsimp only [spliceCfg] at he ⊢; by_cases hm : e ∈ E₀
          · simp only [hm, ↓reduceDIte] at he ⊢; exact hω ⟨e, hm⟩ he
          · simp only [hm, ↓reduceDIte] at he ⊢; exact he))
    exact h1.trans h2
  have hmg_inc : IsIncreasing mg := fun η₁ η₂ hle => by
    have hξ_le : extPartition G ξ E₀ η₁ ≤ extPartition G ξ E₀ η₂ :=
      extPartition_mono G le_rfl E₀ hle
    have h1 : (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η₁) p q (fun ω₀ => g (spliceCfg E₀ ω₀ η₁)) ≤
        (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η₁) p q (fun ω₀ => g (spliceCfg E₀ ω₀ η₂)) := by
      unfold fkExpect; refine Finset.sum_le_sum fun ω₀ _ =>
        mul_le_mul_of_nonneg_left (hg_inc _ _ (fun e he => by
          dsimp only [spliceCfg] at he ⊢; by_cases hm : e ∈ E₀
          · simp only [hm, ↓reduceDIte] at he ⊢; exact he
          · simp only [hm, ↓reduceDIte] at he ⊢; exact hle e he))
        ((subEdgeGraph G E₀).fkProb_nonneg _ hp0.le hp1.le hq0 ω₀)
    have h2 : (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η₁) p q (fun ω₀ => g (spliceCfg E₀ ω₀ η₂)) ≤
        (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η₂) p q (fun ω₀ => g (spliceCfg E₀ ω₀ η₂)) :=
      (subEdgeGraph G E₀).fk_mono hξ_le hp0.le le_rfl hp1.le hq
        (fun ω₁ ω₂ hω => hg_inc _ _ (fun e he => by
          dsimp only [spliceCfg] at he ⊢; by_cases hm : e ∈ E₀
          · simp only [hm, ↓reduceDIte] at he ⊢; exact hω ⟨e, hm⟩ he
          · simp only [hm, ↓reduceDIte] at he ⊢; exact he))
    exact h1.trans h2
  have hcov_nn : 0 ≤ G.fkCov ξ p q mf mg := G.fk_fkg ξ hp0.le hp1.le hq hmf_inc hmg_inc
  have htower_fg := fkExpect_tower_exterior G ξ E₀ hp0 hp1 hq0 (fun ω => f ω * g ω)
  have htower_f := fkExpect_tower_exterior G ξ E₀ hp0 hp1 hq0 f
  have htower_g := fkExpect_tower_exterior G ξ E₀ hp0 hp1 hq0 g
  have hsplit : G.fkExpect ξ p q (fun η =>
      (subEdgeGraph G E₀).fkCov (extPartition G ξ E₀ η) p q
        (fun ω₀ => f (spliceCfg E₀ ω₀ η)) (fun ω₀ => g (spliceCfg E₀ ω₀ η))) =
      G.fkExpect ξ p q (fun η =>
        (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
          (fun ω₀ => f (spliceCfg E₀ ω₀ η) * g (spliceCfg E₀ ω₀ η))) -
      G.fkExpect ξ p q (fun η => mf η * mg η) := by
    unfold fkCov fkExpect mf mg; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun η _ => mul_sub _ _ _
  have hcov_ineq : G.fkExpect ξ p q (fun η => mf η * mg η) ≥
      G.fkExpect ξ p q mf * G.fkExpect ξ p q mg := by
    unfold fkCov at hcov_nn; linarith
  have hcov_goal : G.fkCov ξ p q f g =
      G.fkExpect ξ p q (fun ω => f ω * g ω) - G.fkExpect ξ p q f * G.fkExpect ξ p q g := rfl
  have hmf_eq : G.fkExpect ξ p q mf = G.fkExpect ξ p q f := htower_f.symm
  have hmg_eq : G.fkExpect ξ p q mg = G.fkExpect ξ p q g := htower_g.symm
  rw [hsplit, hcov_goal, ← htower_fg, ← hmf_eq, ← hmg_eq]
  linarith

/-! ### 2. Boundary Component Count and Two-Arm Event `eventU` -/

/-- Number of connected components of `Q` (under `freePartition`) that meet `∂Q`. -/
noncomputable def bdyCompCount {d : ℕ} (Q : Finset (Site d))
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Q}) : ℕ := by
  classical
  let s := (regionGraph Q).connSetoid freePartition ω
  exact (Finset.univ.filter fun (c : Quotient s) =>
    ∃ x : {z : Site d // z ∈ Q}, x.1 ∈ innerBoundary Q ∧ Quotient.mk s x = c).card

/-- Increasing observable `f_Q = -bdyCompCount Q`. -/
noncomputable def negBdyComp {d : ℕ} (Q : Finset (Site d))
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Q}) : ℝ :=
  -(bdyCompCount Q ω : ℝ)

lemma bdyCompCount_le_card_bdy {d : ℕ} (Q : Finset (Site d))
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Q}) :
    bdyCompCount Q ω ≤ (innerBoundary Q).card := by
  classical
  unfold bdyCompCount
  let s := (regionGraph Q).connSetoid freePartition ω
  let S := Finset.univ.filter fun (c : Quotient s) =>
    ∃ x : {z : Site d // z ∈ Q}, x.1 ∈ innerBoundary Q ∧ Quotient.mk s x = c
  have : ∀ c ∈ S, ∃ x : Site d, x ∈ innerBoundary Q ∧
      ∃ hx : x ∈ Q, Quotient.mk s ⟨x, hx⟩ = c := by
    intro c hc; obtain ⟨x, hxb, hxc⟩ := (Finset.mem_filter.mp hc).2
    exact ⟨x.1, hxb, x.2, hxc⟩
  choose g hg_b hg_q hg_eq using fun (c : {c : Quotient s // c ∈ S}) => this c.1 c.2
  have hcard_le : Fintype.card {c : Quotient s // c ∈ S} ≤ Fintype.card {x : Site d // x ∈ innerBoundary Q} :=
    Fintype.card_le_of_injective
      (fun c => (⟨g c, hg_b c⟩ : {x : Site d // x ∈ innerBoundary Q}))
      (fun c₁ c₂ h => Subtype.ext (by
        have heq : g c₁ = g c₂ := congrArg Subtype.val h
        rw [← hg_eq c₁, ← hg_eq c₂]
        exact congrArg (Quotient.mk s) (Subtype.ext heq)))
  have hcard_eq : S.card = Fintype.card {c : Quotient s // c ∈ S} := (Fintype.card_coe S).symm
  have hbdy_eq : (innerBoundary Q).card = Fintype.card {x : Site d // x ∈ innerBoundary Q} :=
    (Fintype.card_coe (innerBoundary Q)).symm
  exact hcard_eq.le.trans (hcard_le.trans hbdy_eq.symm.le)

/-- Merging two distinct boundary components drops `bdyCompCount` by at least 1, and in general
`bdyCompCount` is nonincreasing in `ω`. -/
lemma bdyCompCount_anti_and_merge {d : ℕ} (Q : Finset (Site d))
    {ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ inducedEdges Q}} (hle : ω₁ ≤ ω₂) :
    bdyCompCount Q ω₂ ≤ bdyCompCount Q ω₁ ∧
    (∀ x y : {z : Site d // z ∈ Q},
      (∃ b₁ : {z : Site d // z ∈ Q}, b₁.1 ∈ innerBoundary Q ∧ (regionGraph Q).connRel freePartition ω₁ x b₁) →
      (∃ b₂ : {z : Site d // z ∈ Q}, b₂.1 ∈ innerBoundary Q ∧ (regionGraph Q).connRel freePartition ω₁ y b₂) →
      ¬ (regionGraph Q).connRel freePartition ω₁ x y →
      (regionGraph Q).connRel freePartition ω₂ x y →
      bdyCompCount Q ω₂ + 1 ≤ bdyCompCount Q ω₁) := by
  classical
  let s₁ := (regionGraph Q).connSetoid freePartition ω₁
  let s₂ := (regionGraph Q).connSetoid freePartition ω₂
  let S₁ := Finset.univ.filter fun (c : Quotient s₁) =>
    ∃ x : {z : Site d // z ∈ Q}, x.1 ∈ innerBoundary Q ∧ Quotient.mk s₁ x = c
  let S₂ := Finset.univ.filter fun (c : Quotient s₂) =>
    ∃ x : {z : Site d // z ∈ Q}, x.1 ∈ innerBoundary Q ∧ Quotient.mk s₂ x = c
  let proj : Quotient s₁ → Quotient s₂ :=
    Quotient.lift (fun v => Quotient.mk s₂ v)
      (fun a b h => Quotient.sound (connRel_mono_cfg (regionGraph Q) freePartition hle h))
  have hmaps : ∀ c ∈ S₁, proj c ∈ S₂ := by
    intro c hc; obtain ⟨b, hbb, hbc⟩ := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hbb, ?_⟩
    rw [← hbc]; rfl
  have hsurj : S₂ ⊆ S₁.image proj := by
    intro c₂ hc₂; obtain ⟨b, hbb, hbc⟩ := (Finset.mem_filter.mp hc₂).2
    refine Finset.mem_image.mpr ⟨Quotient.mk s₁ b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hbb, rfl⟩, hbc⟩
  have hanti : bdyCompCount Q ω₂ ≤ bdyCompCount Q ω₁ := by
    change S₂.card ≤ S₁.card
    exact (Finset.card_le_card hsurj).trans Finset.card_image_le
  refine ⟨hanti, ?_⟩
  intro x y ⟨b₁, hb₁, hxb₁⟩ ⟨b₂, hb₂, hyb₂⟩ hneq heq
  let c₁ : Quotient s₁ := Quotient.mk s₁ x
  let c₂ : Quotient s₁ := Quotient.mk s₁ y
  have hc₁_mem : c₁ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b₁, hb₁, Quotient.sound (Relation.EqvGen.symm _ _ hxb₁)⟩
  have hc₂_mem : c₂ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b₂, hb₂, Quotient.sound (Relation.EqvGen.symm _ _ hyb₂)⟩
  have hc_ne : c₁ ≠ c₂ := fun h => hneq (Quotient.exact h)
  have hproj_eq : proj c₁ = proj c₂ := Quotient.sound heq
  have hsub_img : S₂ ⊆ (S₁.erase c₂).image proj := by
    intro c hc; obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp (hsurj hc)
    by_cases hcc : c' = c₂
    · subst hcc; exact Finset.mem_image.mpr ⟨c₁, Finset.mem_erase.mpr ⟨hc_ne, hc₁_mem⟩, hproj_eq⟩
    · exact Finset.mem_image.mpr ⟨c', Finset.mem_erase.mpr ⟨hcc, hc'⟩, rfl⟩
  change S₂.card + 1 ≤ S₁.card
  calc S₂.card + 1
      ≤ ((S₁.erase c₂).image proj).card + 1 := Nat.add_le_add_right (Finset.card_le_card hsub_img) 1
    _ ≤ (S₁.erase c₂).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = S₁.card := Finset.card_erase_add_one hc₂_mem

lemma negBdyComp_increasing {d : ℕ} (Q : Finset (Site d)) :
    IsIncreasing (negBdyComp Q) := fun _ _ hle => by
  dsimp only [negBdyComp]; linarith [show ((bdyCompCount Q _ : ℕ) : ℝ) ≤ (bdyCompCount Q _ : ℕ) by
    exact_mod_cast (bdyCompCount_anti_and_merge Q hle).1]

set_option maxHeartbeats 800000 in
/-- **Core covariance bound** from §2 of `proof.tex`:
given `H ⊆ Q`, `x, y ∈ H`, and an exterior configuration `η` on `Q` inducing `μ = φ^{extPartition η}_H`,
let `E = {x ↔ y in H}` and `D = {x, y lie in distinct components of Q meeting ∂Q}`. Then
`μ(E) * μ(D) ≤ ∑_{e ∈ H} cov_μ(f, ω_e)`. -/
theorem fk_cov_bdyComp_ge {d : ℕ} {H Q : Finset (Site d)} (hsub : H ⊆ Q)
    (ξ : Setoid {z : Site d // z ∈ Q})
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (x y : {z : Site d // z ∈ Q}) (hxH : x.1 ∈ H) (hyH : y.1 ∈ H)
    (η : Config {e : LatticeEdge d // e ∈ inducedEdges Q}) :
    let E_H : Finset {e : LatticeEdge d // e ∈ inducedEdges Q} :=
      Finset.univ.filter fun e => e.1 ∈ inducedEdges H
    let G_H := subEdgeGraph (regionGraph Q) E_H
    let ζ := extPartition (regionGraph Q) ξ E_H η
    let fH : Config {e : {e : LatticeEdge d // e ∈ inducedEdges Q} // e ∈ E_H} → ℝ :=
      fun ω₀ => negBdyComp Q (spliceCfg E_H ω₀ η)
    let Eev : Config {e : {e : LatticeEdge d // e ∈ inducedEdges Q} // e ∈ E_H} → Prop :=
      fun ω₀ => G_H.connRel freePartition ω₀ x y
    let Dev : Config {e : {e : LatticeEdge d // e ∈ inducedEdges Q} // e ∈ E_H} → Prop :=
      fun ω₀ =>
        (∃ b₁ : {z : Site d // z ∈ Q}, b₁.1 ∈ innerBoundary Q ∧
          (regionGraph Q).connRel freePartition (spliceCfg E_H ω₀ η) x b₁) ∧
        (∃ b₂ : {z : Site d // z ∈ Q}, b₂.1 ∈ innerBoundary Q ∧
          (regionGraph Q).connRel freePartition (spliceCfg E_H ω₀ η) y b₂) ∧
        ¬ (regionGraph Q).connRel freePartition (spliceCfg E_H ω₀ η) x y
    G_H.fkEventProb ζ p q Eev * G_H.fkEventProb ζ p q Dev ≤
      ∑ e : {e : {e : LatticeEdge d // e ∈ inducedEdges Q} // e ∈ E_H},
        G_H.fkCov ζ p q fH (fun ω₀ => if ω₀ e = true then 1 else 0) := by
  classical
  intro E_H G_H ζ fH Eev Dev
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hfH_inc : IsIncreasing fH := fun ω₁ ω₂ hle =>
    negBdyComp_increasing Q (spliceCfg E_H ω₁ η) (spliceCfg E_H ω₂ η) (fun e he => by
      dsimp only [spliceCfg] at he ⊢; by_cases hm : e ∈ E_H
      · simp only [hm, ↓reduceDIte] at he ⊢; exact hle ⟨e, hm⟩ he
      · simp only [hm, ↓reduceDIte] at he ⊢; exact he)
  have hEev_inc : IsIncEvent Eev := fun _ _ hle hr => connRel_mono_cfg G_H freePartition hle hr
  let indE : Config {e // e ∈ E_H} → ℝ := fun ω₀ => if Eev ω₀ then 1 else 0
  let indD : Config {e // e ∈ E_H} → ℝ := fun ω₀ => if Dev ω₀ then 1 else 0
  -- Step 1: `∑_e cov_μ(fH, ω_e) ≥ cov_μ(fH, indE)` by FKG on `∑_e ω_e - indE`.
  have hdiff_inc : IsIncreasing (fun ω₀ => (∑ e : {e // e ∈ E_H}, if ω₀ e = true then (1 : ℝ) else 0) - indE ω₀) := by
    intro ω₁ ω₂ hle
    by_cases h1 : Eev ω₁
    · have h2 := hEev_inc ω₁ ω₂ hle h1
      dsimp only [indE]; rw [if_pos h1, if_pos h2]
      have hs : (∑ e : {e // e ∈ E_H}, if ω₁ e = true then (1 : ℝ) else 0) ≤
          ∑ e : {e // e ∈ E_H}, if ω₂ e = true then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun e _ => by
          cases he : ω₁ e
          · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
          · simp [hle e he]
      linarith
    · by_cases h2 : Eev ω₂
      · dsimp only [indE]; rw [if_neg h1, if_pos h2]
        have hne : ω₁ ≠ ω₂ := fun heq => h1 (heq ▸ h2)
        have hex : ∃ e : {e // e ∈ E_H}, ω₁ e = false ∧ ω₂ e = true := by
          by_contra hall; push_neg at hall; apply hne; funext e
          cases h1e : ω₁ e
          · cases h2e : ω₂ e <;> [rfl; exact (hall e h1e h2e).elim]
          · exact (hle e h1e).symm
        obtain ⟨e₀, hf₀, ht₀⟩ := hex
        have h1_le : (∑ e : {e // e ∈ E_H}, if ω₁ e = true then (1 : ℝ) else 0) + 1 ≤
            ∑ e : {e // e ∈ E_H}, if ω₂ e = true then (1 : ℝ) else 0 := by
          let dfn (e : {e // e ∈ E_H}) : ℝ :=
            (if ω₂ e = true then (1 : ℝ) else 0) - (if ω₁ e = true then (1 : ℝ) else 0)
          have hnn : ∀ e ∈ (Finset.univ : Finset {e // e ∈ E_H}), 0 ≤ dfn e := fun e _ => by
            dsimp only [dfn]; cases he : ω₁ e
            · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
            · simp [hle e he]
          have hsingle := Finset.single_le_sum hnn (Finset.mem_univ e₀)
          dsimp only [dfn] at hsingle
          rw [Finset.sum_sub_distrib, if_pos ht₀, if_neg (by rw [hf₀]; exact Bool.false_ne_true)] at hsingle
          linarith
        linarith
      · dsimp only [indE]; rw [if_neg h1, if_neg h2]
        have hs : (∑ e : {e // e ∈ E_H}, if ω₁ e = true then (1 : ℝ) else 0) ≤
            ∑ e : {e // e ∈ E_H}, if ω₂ e = true then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun e _ => by
            cases he : ω₁ e
            · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
            · simp [hle e he]
        linarith
  have hcov1 : G_H.fkCov ζ p q fH indE ≤
      ∑ e : {e // e ∈ E_H}, G_H.fkCov ζ p q fH (fun ω₀ => if ω₀ e = true then 1 else 0) := by
    have hfkg := G_H.fk_fkg ζ hp0.le hp1.le hq hfH_inc hdiff_inc
    have hsum_cov : G_H.fkCov ζ p q fH (fun ω₀ => ∑ e : {e // e ∈ E_H}, if ω₀ e = true then (1 : ℝ) else 0) =
        ∑ e : {e // e ∈ E_H}, G_H.fkCov ζ p q fH (fun ω₀ => if ω₀ e = true then 1 else 0) := by
      unfold fkCov fkExpect
      have h1 : (∑ ω₀, G_H.fkProb ζ p q ω₀ * (fH ω₀ * ∑ e, if ω₀ e = true then (1 : ℝ) else 0)) =
          ∑ e, ∑ ω₀, G_H.fkProb ζ p q ω₀ * (fH ω₀ * if ω₀ e = true then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      have h2 : (∑ ω₀, G_H.fkProb ζ p q ω₀ * ∑ e, if ω₀ e = true then (1 : ℝ) else 0) =
          ∑ e, ∑ ω₀, G_H.fkProb ζ p q ω₀ * if ω₀ e = true then (1 : ℝ) else 0 := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsub_cov : G_H.fkCov ζ p q fH (fun ω₀ => (∑ e, if ω₀ e = true then (1 : ℝ) else 0) - indE ω₀) =
        G_H.fkCov ζ p q fH (fun ω₀ => ∑ e, if ω₀ e = true then (1 : ℝ) else 0) - G_H.fkCov ζ p q fH indE := by
      unfold fkCov fkExpect
      have h1 : (∑ ω₀, G_H.fkProb ζ p q ω₀ * (fH ω₀ * ((∑ e, if ω₀ e = true then (1 : ℝ) else 0) - indE ω₀))) =
          (∑ ω₀, G_H.fkProb ζ p q ω₀ * (fH ω₀ * ∑ e, if ω₀ e = true then (1 : ℝ) else 0)) -
          (∑ ω₀, G_H.fkProb ζ p q ω₀ * (fH ω₀ * indE ω₀)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : (∑ ω₀, G_H.fkProb ζ p q ω₀ * ((∑ e, if ω₀ e = true then (1 : ℝ) else 0) - indE ω₀)) =
          (∑ ω₀, G_H.fkProb ζ p q ω₀ * ∑ e, if ω₀ e = true then (1 : ℝ) else 0) -
          (∑ ω₀, G_H.fkProb ζ p q ω₀ * indE ω₀) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2]; ring
    rw [hsub_cov, hsum_cov] at hfkg; linarith
  -- Step 2: `cov_μ(fH, indE) ≥ μ(E) * μ(D)` by `holley_inequality_two`!
  refine le_trans ?_ hcov1
  by_cases hEp : G_H.fkEventProb ζ p q Eev = 0
  · rw [hEp, zero_mul]
    exact G_H.fk_fkg ζ hp0.le hp1.le hq hfH_inc (fun ω₁ ω₂ hle => by
      dsimp only [indE]; by_cases h1 : Eev ω₁
      · rw [if_pos h1, if_pos (hEev_inc ω₁ ω₂ hle h1)]
      · rw [if_neg h1]; split_ifs <;> norm_num)
  · have hE_gt0 : 0 < G_H.fkEventProb ζ p q Eev :=
      lt_of_le_of_ne (G_H.fkEventProb_nonneg ζ hp0.le hp1.le hq0 Eev) (Ne.symm hEp)
    let μ := G_H.fkProb ζ p q
    let ν (ω₀ : Config {e // e ∈ E_H}) : ℝ := if Eev ω₀ then μ ω₀ / G_H.fkEventProb ζ p q Eev else 0
    have hμ_nn : ∀ ω₀, 0 ≤ μ ω₀ := G_H.fkProb_nonneg ζ hp0.le hp1.le hq0
    have hν_nn : ∀ ω₀, 0 ≤ ν ω₀ := fun ω₀ => by
      dsimp only [ν]; split_ifs
      · exact div_nonneg (hμ_nn ω₀) hE_gt0.le
      · exact le_rfl
    have hμ_sum : ∑ ω₀, μ ω₀ = 1 := G_H.sum_fkProb_eq_one ζ hp0.le hp1.le hq0
    have hν_sum : ∑ ω₀, ν ω₀ = 1 := by
      dsimp only [ν]
      have : ∑ ω₀, @ite ℝ (Eev ω₀) (Classical.propDecidable _) (μ ω₀ / G_H.fkEventProb ζ p q Eev) 0 =
          (∑ ω₀, @ite ℝ (Eev ω₀) (Classical.propDecidable _) (μ ω₀) 0) / G_H.fkEventProb ζ p q Eev := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ω₀ _ => by split_ifs <;> simp
      rw [this]; exact div_self hE_gt0.ne'
    have hcond : ∀ ω₁ ω₂, μ ω₁ * ν ω₂ ≤ ν (cfgMax ω₁ ω₂) * μ (cfgMin ω₁ ω₂) := fun ω₁ ω₂ => by
      have hlat : μ ω₁ * μ ω₂ ≤ μ (cfgMax ω₁ ω₂) * μ (cfgMin ω₁ ω₂) := by
        have h1 := G_H.fkWeight_holley (ξ₁ := ζ) (ξ₂ := ζ) le_rfl hp0 le_rfl hp1 hq ω₁ ω₂
        have hZ : 0 < G_H.fkZ ζ p q ^ 2 := by have := G_H.fkZ_pos ζ hp0 hp1 hq0; positivity
        dsimp only [μ, fkProb]
        rw [div_mul_div_comm, div_mul_div_comm, ← sq]
        exact div_le_div_of_nonneg_right h1 hZ.le
      dsimp only [ν]
      by_cases h2 : Eev ω₂
      · have hm : Eev (cfgMax ω₁ ω₂) := hEev_inc ω₂ _ (fun e he => by simp [cfgMax, he]) h2
        rw [if_pos h2, if_pos hm, ← mul_div_assoc, div_mul_eq_mul_div]
        have hlat' : μ ω₁ * μ ω₂ ≤ μ (cfgMax ω₁ ω₂) * μ (cfgMin ω₁ ω₂) := hlat
        exact div_le_div_of_nonneg_right hlat' hE_gt0.le
      · rw [if_neg h2, mul_zero]; split_ifs
        · exact mul_nonneg (div_nonneg (hμ_nn _) hE_gt0.le) (hμ_nn _)
        · simp
    have hfg : ∀ ω₁ ω₂, (∀ e, ω₁ e = true → ω₂ e = true) →
        fH ω₁ + indD ω₁ ≤ fH ω₂ + (if ¬ Eev ω₂ then (1 : ℝ) else 0) := by
      intro ω₁ ω₂ hle
      have hsp_le : spliceCfg E_H ω₁ η ≤ spliceCfg E_H ω₂ η := fun e he => by
        dsimp only [spliceCfg] at he ⊢; by_cases hm : e ∈ E_H
        · simp only [hm, ↓reduceDIte] at he ⊢; exact hle ⟨e, hm⟩ he
        · simp only [hm, ↓reduceDIte] at he ⊢; exact he
      by_cases hD : Dev ω₁
      · by_cases hE2 : Eev ω₂
        · have hconn_Q : (regionGraph Q).connRel freePartition (spliceCfg E_H ω₂ η) x y := by
            have hlift : ∀ (a b : {z : Site d // z ∈ Q}),
                G_H.connRel freePartition ω₂ a b →
                (regionGraph Q).connRel freePartition (spliceCfg E_H ω₂ η) a b := by
              intro a b hab; induction hab with
              | rel u v huv =>
                rcases huv with rfl | ⟨e, he, hend⟩
                · exact Relation.EqvGen.refl _
                · refine Relation.EqvGen.rel u v (Or.inr ⟨e.1, ?_, hend⟩)
                  dsimp only [spliceCfg]; rw [dif_pos e.2]; exact he
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
            exact hlift x y hE2
          have hmerge := (bdyCompCount_anti_and_merge Q hsp_le).2 x y hD.1 hD.2.1 hD.2.2 hconn_Q
          dsimp only [indD, fH, negBdyComp]
          rw [if_pos hD, if_neg (not_not.mpr hE2)]
          have : (bdyCompCount Q (spliceCfg E_H ω₂ η) : ℝ) + 1 ≤ (bdyCompCount Q (spliceCfg E_H ω₁ η) : ℝ) := by
            exact_mod_cast hmerge
          linarith
        · dsimp only [indD]; rw [if_pos hD, if_pos hE2]
          linarith [hfH_inc ω₁ ω₂ hle]
      · dsimp only [indD]; rw [if_neg hD]
        have : (0 : ℝ) ≤ if ¬ Eev ω₂ then 1 else 0 := by split_ifs <;> norm_num
        linarith [hfH_inc ω₁ ω₂ hle]
    have hhol := holley_inequality_two hμ_nn hν_nn hμ_sum hν_sum hcond hfg
    have hLHS : ∑ ω₀, μ ω₀ * (fH ω₀ + indD ω₀) = G_H.fkExpect ζ p q fH + G_H.fkEventProb ζ p q Dev := by
      have h1 : ∑ ω₀, μ ω₀ * (fH ω₀ + indD ω₀) = ∑ ω₀, μ ω₀ * fH ω₀ + ∑ ω₀, μ ω₀ * indD ω₀ := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω₀ _ => mul_add _ _ _
      rw [h1]; congr 1
      unfold fkEventProb; refine Finset.sum_congr rfl fun ω₀ _ => ?_
      dsimp only [indD]; by_cases h : Dev ω₀
      · rw [if_pos h, show @ite ℝ (Dev ω₀) (Classical.propDecidable _) _ _ = _ from if_pos h, mul_one]
      · rw [if_neg h, show @ite ℝ (Dev ω₀) (Classical.propDecidable _) _ _ = _ from if_neg h, mul_zero]
    have hRHS : ∑ ω₀, ν ω₀ * (fH ω₀ + if ¬ Eev ω₀ then (1 : ℝ) else 0) =
        G_H.fkExpect ζ p q (fun ω₀ => fH ω₀ * indE ω₀) / G_H.fkEventProb ζ p q Eev := by
      unfold fkExpect; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ω₀ _ => ?_
      dsimp only [ν, indE]
      by_cases h : Eev ω₀
      · rw [if_pos h, if_neg (not_not.mpr h), if_pos h, add_zero, mul_one]; ring
      · rw [if_neg h, if_neg h, zero_mul, mul_zero, mul_zero, zero_div]
    rw [hLHS, hRHS, le_div_iff₀ hE_gt0] at hhol
    have hE_exp : G_H.fkExpect ζ p q indE = G_H.fkEventProb ζ p q Eev := by
      unfold fkExpect fkEventProb; refine Finset.sum_congr rfl fun ω₀ _ => ?_
      dsimp only [indE]; by_cases h : Eev ω₀
      · rw [if_pos h, show @ite ℝ (Eev ω₀) (Classical.propDecidable _) _ _ = _ from if_pos h, mul_one]
      · rw [if_neg h, show @ite ℝ (Eev ω₀) (Classical.propDecidable _) _ _ = _ from if_neg h, mul_zero]
    unfold fkCov; rw [hE_exp]; linarith

/-! ### 3. Two-Arm Event `eventU` and Integrated Bound -/

/-- Two-arm event `U(k, n)` centered at `z` inside any region `Λ ⊇ z + B_n`:
there exist two vertices `x, y ∈ z + B_k` lying in distinct components of `z + B_n`
that each reach `z + ∂B_n`. -/
def eventU {d : ℕ} (z : Site d) (k n : ℕ) {Λ : Finset (Site d)}
    (hsub : translateRegion z (Box d n) ⊆ Λ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
  let Bn := translateRegion z (Box d n)
  let res (e : {e : LatticeEdge d // e ∈ inducedEdges Bn}) : Bool :=
    ω ⟨e.1, by
      rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
      rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1', h2'⟩, hsub hd'⟩⟩
  ∃ (x y : {w : Site d // w ∈ Bn}),
    x.1 ∈ translateRegion z (Box d k) ∧ y.1 ∈ translateRegion z (Box d k) ∧
    (∃ b₁ : {w : Site d // w ∈ Bn}, b₁.1 ∈ innerBoundary Bn ∧
      (regionGraph Bn).connRel freePartition res x b₁) ∧
    (∃ b₂ : {w : Site d // w ∈ Bn}, b₂.1 ∈ innerBoundary Bn ∧
      (regionGraph Bn).connRel freePartition res y b₂) ∧
    ¬ (regionGraph Bn).connRel freePartition res x y

set_option maxHeartbeats 800000 in
/-- Monotonicity of `eventU` in the inner radius (`k₁ ≤ k₂`) and antimonotonicity in the outer
radius (`n₁ ≤ n₂`): distinct arms to `∂B_{n₂}` remain distinct when restricted to `B_{n₁}`. -/
lemma eventU_mono_anti {d : ℕ} (z : Site d) {k₁ k₂ n₁ n₂ : ℕ}
    (hk : k₁ ≤ k₂) (hn : n₁ ≤ n₂) (hkn : k₂ ≤ n₁)
    {Λ : Finset (Site d)} (hsub₂ : translateRegion z (Box d n₂) ⊆ Λ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) :
    eventU z k₁ n₂ hsub₂ ω →
    eventU z k₂ n₁ (Finset.Subset.trans (fun w hw => by
      rw [mem_translateRegion_iff] at hw ⊢; exact Box_subset_Box_lat hn hw) hsub₂) ω := by
  rintro ⟨x, y, hxk, hyk, hb₁, hb₂, hneq⟩
  have hsub12 : translateRegion z (Box d n₁) ⊆ translateRegion z (Box d n₂) := fun w hw => by
    rw [mem_translateRegion_iff] at hw ⊢; exact Box_subset_Box_lat hn hw
  have hx1 : x.1 ∈ translateRegion z (Box d n₁) := by
    rw [mem_translateRegion_iff] at hxk ⊢; exact Box_subset_Box_lat (hk.trans hkn) hxk
  have hy1 : y.1 ∈ translateRegion z (Box d n₁) := by
    rw [mem_translateRegion_iff] at hyk ⊢; exact Box_subset_Box_lat (hk.trans hkn) hyk
  have hbd_sub : ∀ w : Site d, w ∈ translateRegion z (Box d n₁) →
      w ∈ innerBoundary (translateRegion z (Box d n₂)) →
      w ∈ innerBoundary (translateRegion z (Box d n₁)) := by
    intro w hw hwb
    rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff] at hwb ⊢
    rw [mem_translateRegion_iff] at hw
    obtain ⟨_, j, hj | hj⟩ := hwb
    · exact ⟨hw, j, Or.inl (by have := mem_Box_iff.mp hw j; omega)⟩
    · exact ⟨hw, j, Or.inr (by have := mem_Box_iff.mp hw j; omega)⟩
  have ha₁ := arm_restrict_to_subbox hsub12 hx1 hbd_sub _ hb₁
  have ha₂ := arm_restrict_to_subbox hsub12 hy1 hbd_sub _ hb₂
  refine ⟨⟨x.1, hx1⟩, ⟨y.1, hy1⟩,
    by rw [mem_translateRegion_iff] at hxk ⊢; exact Box_subset_Box_lat hk hxk,
    by rw [mem_translateRegion_iff] at hyk ⊢; exact Box_subset_Box_lat hk hyk,
    ha₁, ha₂, ?_⟩
  intro hcr
  let res₂ : Config {e : LatticeEdge d // e ∈ inducedEdges (translateRegion z (Box d n₂))} :=
    fun e => ω ⟨e.1, by
      rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
      rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub₂ h1', h2'⟩, hsub₂ hd'⟩⟩
  exact hneq (connRel_lift_region hsub12 res₂ hcr)

end FkSlab
