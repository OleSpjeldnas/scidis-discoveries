import FkSlab.LocalTwoArm

/-!
# General Sub-Box Sandwich Comparison & Torus Embedding

This module proves ONE ultra-clean general theorem `fk_embed_any_event_diff_free`:
whenever a finite graph `H` embeds into a finite graph `G` (with ANY boundary condition `ξ`)
as an induced edge set `E₀` (via `vEmb` injective and `eMap`), then for **EVERY**
event `A` supported on `S_H ⊆ E_H` (monotone or NOT, e.g. `eventU`),
`|G.fkEventProb ξ p q (A ∘ res) - H.fkEventProb ⊥ p q A| ≤ ∑_{e ∈ S_H} (E^ξ_G[ω_e] - E^⊥_H[ω_e])`.

This handles regions AND periodic tori uniformly with zero duplication!
-/

namespace FkSlab

open FinGraph

/-- **General arbitrary-event comparison to a free embedded subgraph**:
given an embedding of `H = FinGraph V_H E_H` into `G = FinGraph V E` onto an edge subset
`E₀ ⊆ E` such that vertices outside `range(vEmb)` have no incident edges in `E₀`, for any
boundary condition `ξ` on `G` and any event `A` depending only on a subset `S_H ⊆ E_H`:
`|G.fkEventProb ξ p q (A ∘ res) - H.fkEventProb ⊥ p q A| ≤ ∑_{e ∈ S_H} (E^ξ_G[ω_e] - E^⊥_H[ω_e])`. -/
theorem fk_embed_any_event_diff_free
    {V E V_H E_H : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [Fintype V_H] [Fintype E_H] [DecidableEq V_H] [DecidableEq E_H]
    (G : FinGraph V E) (ξ : Setoid V) (H : FinGraph V_H E_H)
    (E₀ : Finset E) (vEmb : V_H → V) (hv_inj : Function.Injective vEmb)
    (eMap : {e : E // e ∈ E₀} ≃ E_H)
    (hend : ∀ e : {e : E // e ∈ E₀},
      (G.src e.1 = vEmb (H.src (eMap e)) ∧ G.dst e.1 = vEmb (H.dst (eMap e))) ∨
      (G.src e.1 = vEmb (H.dst (eMap e)) ∧ G.dst e.1 = vEmb (H.src (eMap e))))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (S_H : Finset E_H) (A : Config E_H → Prop)
    (hA_loc : ∀ ω₁ ω₂, (∀ e ∈ S_H, ω₁ e = ω₂ e) → (A ω₁ ↔ A ω₂)) :
    let resG (ω : Config E) : Config E_H := fun e => ω (eMap.symm e).1
    |G.fkEventProb ξ p q (fun ω => A (resG ω)) - H.fkEventProb freePartition p q A| ≤
    ∑ e ∈ S_H, (G.fkExpect ξ p q (fun ω => if ω (eMap.symm e).1 = true then 1 else 0) -
                H.fkExpect freePartition p q (fun ω => if ω e = true then 1 else 0)) := by
  classical
  intro resG
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let G₀ := subEdgeGraph G E₀
  let imgV : Finset V := Finset.univ.image vEmb
  let C : ℕ := (Finset.univ \ imgV).card
  have hconn_free_iff : ∀ (ω₀ : Config {e : E // e ∈ E₀}) (u v : V_H),
      G₀.connRel freePartition ω₀ (vEmb u) (vEmb v) ↔
      H.connRel freePartition (fun e => ω₀ (eMap.symm e)) u v := by
    intro ω₀ u v; constructor
    · intro hr
      let P (a b : V) : Prop :=
        (a = b) ∨ (∃ (x y : V_H), a = vEmb x ∧ b = vEmb y ∧
          H.connRel freePartition (fun e => ω₀ (eMap.symm e)) x y)
      have hP : ∀ a b, G₀.connRel freePartition ω₀ a b → P a b := by
        intro a b hab; induction hab with
        | rel x y hxy =>
          rcases hxy with rfl | ⟨e, he, hends⟩
          · exact Or.inl rfl
          · have he' : (fun e => ω₀ (eMap.symm e)) (eMap e) = true := by simpa using he
            have hrelH : H.connRel freePartition (fun e => ω₀ (eMap.symm e)) (H.src (eMap e)) (H.dst (eMap e)) :=
              Relation.EqvGen.rel _ _ (Or.inr ⟨eMap e, he', Or.inl ⟨rfl, rfl⟩⟩)
            rcases hend e with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨_, _, hs, hd, hrelH⟩
            · exact Or.inr ⟨_, _, hd, hs, Relation.EqvGen.symm _ _ hrelH⟩
            · exact Or.inr ⟨_, _, hs, hd, Relation.EqvGen.symm _ _ hrelH⟩
            · exact Or.inr ⟨_, _, hd, hs, hrelH⟩
        | refl _ => exact Or.inl rfl
        | symm _ _ _ ih =>
          rcases ih with rfl | ⟨x, y, hx, hy, hxy⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨y, x, hy, hx, Relation.EqvGen.symm _ _ hxy⟩
        | trans _ _ _ _ _ ih1 ih2 =>
          rcases ih1 with rfl | ⟨x, y, hx, hy, h1⟩
          · exact ih2
          · rcases ih2 with rfl | ⟨y', z, hy', hz, h2⟩
            · exact Or.inr ⟨x, y, hx, hy, h1⟩
            · have hy_eq : y = y' := hv_inj (hy.symm.trans hy')
              subst hy_eq; exact Or.inr ⟨x, z, hx, hz, Relation.EqvGen.trans _ _ _ h1 h2⟩
      rcases hP (vEmb u) (vEmb v) hr with heq | ⟨x, y, hx, hy, hxy⟩
      · rw [hv_inj heq]; exact Relation.EqvGen.refl _
      · rw [hv_inj hx, hv_inj hy]; exact hxy
    · intro hr; induction hr with
      | rel x y hxy =>
        rcases hxy with rfl | ⟨e, he, hends⟩
        · exact Relation.EqvGen.refl _
        · have he0 : ω₀ (eMap.symm e) = true := he
          have hs_e := hend (eMap.symm e)
          rw [eMap.apply_symm_apply] at hs_e
          rcases hs_e with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e, he0, Or.inl ⟨hs, hd⟩⟩)
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e, he0, Or.inr ⟨hs, hd⟩⟩)
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e, he0, Or.inr ⟨hs, hd⟩⟩)
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e, he0, Or.inl ⟨hs, hd⟩⟩)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hcomp_free : ∀ ω₀ : Config {e : E // e ∈ E₀},
      G₀.compCount freePartition ω₀ = H.compCount freePartition (fun e => ω₀ (eMap.symm e)) + C := by
    intro ω₀
    classical
    let cG := G₀.connSetoid freePartition ω₀
    let cH := H.connSetoid freePartition (fun e => ω₀ (eMap.symm e))
    have hout_iso : ∀ a b : V, a ∉ imgV → (G₀.connRel freePartition ω₀ a b ↔ a = b) := by
      intro a b ha; constructor
      · intro hr
        let P (x y : V) : Prop := (x ∉ imgV → x = y) ∧ (y ∉ imgV → x = y)
        have hP : ∀ x y, G₀.connRel freePartition ω₀ x y → P x y := by
          intro x y h; induction h with
          | rel u v huv =>
            rcases huv with rfl | ⟨e, _, hends⟩
            · exact ⟨fun _ => rfl, fun _ => rfl⟩
            · rcases hend e with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨fun h => (h (hs ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim,
                       fun h => (h (hd ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim⟩
              · exact ⟨fun h => (h (hd ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim,
                       fun h => (h (hs ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim⟩
              · exact ⟨fun h => (h (hs ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim,
                       fun h => (h (hd ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim⟩
              · exact ⟨fun h => (h (hd ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim,
                       fun h => (h (hs ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim⟩
          | refl _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
          | symm _ _ _ ih => exact ⟨fun h => (ih.2 h).symm, fun h => (ih.1 h).symm⟩
          | trans _ _ _ _ _ ih1 ih2 =>
            exact ⟨fun h => (ih1.1 h).trans (ih2.1 ((ih1.1 h) ▸ h)),
                   fun h => (ih1.2 ((ih2.2 h) ▸ h)).trans (ih2.2 h)⟩
        exact (hP a b hr).1 ha
      · intro h; rw [h]; exact Relation.EqvGen.refl _
    let fBij : Quotient cH ⊕ {x : V // x ∈ Finset.univ \ imgV} → Quotient cG :=
      Sum.elim
        (Quotient.lift (fun u => Quotient.mk cG (vEmb u))
          (fun a b h => Quotient.sound ((hconn_free_iff ω₀ a b).mpr h)))
        (fun x => Quotient.mk cG x.1)
    have hbij : Function.Bijective fBij := by
      constructor
      · rintro (a | x) (b | y) hab
        · congr 1; refine Quotient.inductionOn₂ a b (fun u v huv => ?_) hab
          exact Quotient.sound ((hconn_free_iff ω₀ u v).mp (Quotient.exact huv))
        · exfalso
          have hy_out : y.1 ∉ imgV := (Finset.mem_sdiff.mp y.2).2
          have hEq : ∃ u, vEmb u = y.1 := Quotient.inductionOn a (fun u h =>
            ⟨u, ((hout_iso y.1 (vEmb u) hy_out).mp (Relation.EqvGen.symm _ _ (Quotient.exact h))).symm⟩) hab
          obtain ⟨u, hu⟩ := hEq
          exact hy_out (hu ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · exfalso
          have hx_out : x.1 ∉ imgV := (Finset.mem_sdiff.mp x.2).2
          have hEq : ∃ v, x.1 = vEmb v := Quotient.inductionOn b (fun v h =>
            ⟨v, (hout_iso x.1 (vEmb v) hx_out).mp (Quotient.exact h)⟩) hab
          obtain ⟨v, hv⟩ := hEq
          exact hx_out (hv ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · congr 1; apply Subtype.ext
          exact (hout_iso x.1 y.1 (Finset.mem_sdiff.mp x.2).2).mp (Quotient.exact hab)
      · intro qv; refine Quotient.inductionOn qv fun v => ?_
        by_cases hv : v ∈ imgV
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
          exact ⟨Sum.inl (Quotient.mk cH u), rfl⟩
        · exact ⟨Sum.inr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩, rfl⟩
    unfold compCount
    letI : Fintype {x : V // x ∈ Finset.univ \ imgV} := Finset.Subtype.fintype (Finset.univ \ imgV)
    convert
      (show Fintype.card (Quotient cG) = Fintype.card (Quotient cH) + C from by
        calc Fintype.card (Quotient cG)
            = Fintype.card (Quotient cH ⊕ {x : V // x ∈ Finset.univ \ imgV}) :=
              Fintype.card_congr (Equiv.ofBijective fBij hbij).symm
          _ = Fintype.card (Quotient cH) + Fintype.card {x : V // x ∈ Finset.univ \ imgV} :=
              Fintype.card_sum
          _ = Fintype.card (Quotient cH) + C := by
              congr 1; exact Fintype.card_coe (Finset.univ \ imgV))
  have hexp_free : ∀ fH : Config E_H → ℝ,
      G₀.fkExpect freePartition p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e))) =
      H.fkExpect freePartition p q fH := by
    intro fH
    have hwt : ∀ ω₀ : Config {e : E // e ∈ E₀},
        G₀.fkWeight freePartition p q ω₀ = q ^ C * H.fkWeight freePartition p q (fun e => ω₀ (eMap.symm e)) := by
      intro ω₀
      have ho : openCount ω₀ = openCount (fun e => ω₀ (eMap.symm e)) := by
        unfold openCount
        refine Finset.card_bij (fun e _ => eMap e)
          (fun e he => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; simpa using he)
          (fun _ _ _ _ h => eMap.injective h)
          (fun e he => ⟨eMap.symm e, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he,
            eMap.apply_symm_apply e⟩)
      have hc : closedCount ω₀ = closedCount (fun e => ω₀ (eMap.symm e)) := by
        have h1 := openCount_add_closedCount ω₀
        have h2 := openCount_add_closedCount (fun e => ω₀ (eMap.symm e))
        have hcard : Fintype.card {e : E // e ∈ E₀} = Fintype.card E_H := Fintype.card_congr eMap
        omega
      unfold fkWeight; rw [hcomp_free ω₀, ho, hc, pow_add]; ring
    have hZ : G₀.fkZ freePartition p q = q ^ C * H.fkZ freePartition p q := by
      unfold fkZ; rw [Finset.mul_sum]
      refine Finset.sum_bij (fun ω₀ _ => fun e => ω₀ (eMap.symm e))
        (fun _ _ => Finset.mem_univ _)
        (fun ω₁ _ ω₂ _ h => by funext e; simpa using congrFun h (eMap e))
        (fun ω₁ _ => ⟨fun e => ω₁ (eMap e), Finset.mem_univ _, by funext e; simp⟩)
        (fun ω₀ _ => hwt ω₀)
    have hqC_ne : q ^ C ≠ 0 := by positivity
    unfold fkExpect fkProb; rw [hZ]
    refine Finset.sum_bij (fun ω₀ _ => fun e => ω₀ (eMap.symm e))
      (fun _ _ => Finset.mem_univ _)
      (fun ω₁ _ ω₂ _ h => by funext e; simpa using congrFun h (eMap e))
      (fun ω₁ _ => ⟨fun e => ω₁ (eMap e), Finset.mem_univ _, by funext e; simp⟩)
      (fun ω₀ _ => by rw [hwt ω₀, mul_div_mul_left _ _ hqC_ne])
  let fG (ω : Config E) : ℝ := if A (resG ω) then 1 else 0
  let fH (ω : Config E_H) : ℝ := if A ω then 1 else 0
  have hpG : G.fkEventProb ξ p q (fun ω => A (resG ω)) = G.fkExpect ξ p q fG := by
    unfold fkEventProb fkExpect; refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [fG]; by_cases h : A (resG ω)
    · rw [show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from if_pos h, if_pos h, mul_one]
    · rw [show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from if_neg h, if_neg h, mul_zero]
  have hpH : H.fkEventProb freePartition p q A = H.fkExpect freePartition p q fH := by
    unfold fkEventProb fkExpect; refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [fH]; by_cases h : A ω
    · rw [show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from if_pos h, if_pos h, mul_one]
    · rw [show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from if_neg h, if_neg h, mul_zero]
  have hcond_abs : ∀ η : Config E,
      |G₀.fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e))) -
       G₀.fkExpect freePartition p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e)))| ≤
      ∑ e ∈ S_H, (G₀.fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => if ω₀ (eMap.symm e) = true then 1 else 0) -
                  G₀.fkExpect freePartition p q (fun ω₀ => if ω₀ (eMap.symm e) = true then 1 else 0)) := by
    intro η
    obtain ⟨π, hnn, _, hord, hm1, hm2⟩ :=
      fk_monotone_coupling G₀ (bot_le : freePartition ≤ extPartition G ξ E₀ η) hp0 le_rfl hp1 hq
    have hE1 : G₀.fkExpect freePartition p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e))) =
        ∑ pr, π pr * fH (fun e => pr.1 (eMap.symm e)) := by
      rw [Fintype.sum_prod_type]; unfold fkExpect
      exact Finset.sum_congr rfl fun ω₁ _ => by
        dsimp only; rw [← Finset.sum_mul, hm1 ω₁]; rfl
    have hE2 : G₀.fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e))) =
        ∑ pr, π pr * fH (fun e => pr.2 (eMap.symm e)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]; unfold fkExpect
      exact Finset.sum_congr rfl fun ω₂ _ => by
        dsimp only; rw [← Finset.sum_mul, hm2 ω₂]
    have hdiff_e : ∀ e ∈ S_H,
        G₀.fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => if ω₀ (eMap.symm e) = true then 1 else 0) -
        G₀.fkExpect freePartition p q (fun ω₀ => if ω₀ (eMap.symm e) = true then 1 else 0) =
        ∑ pr, π pr * (if pr.1 (eMap.symm e) ≠ pr.2 (eMap.symm e) then (1 : ℝ) else 0) := by
      intro e _
      have he1 : G₀.fkExpect freePartition p q (fun ω₀ => if ω₀ (eMap.symm e) = true then 1 else 0) =
          ∑ pr, π pr * (if pr.1 (eMap.symm e) = true then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type]; unfold fkExpect
        exact Finset.sum_congr rfl fun ω₁ _ => by
          dsimp only; rw [show G₀.fkProb freePartition p q ω₁ = G₀.fkProb ⊥ p q ω₁ from rfl, ← hm1 ω₁, Finset.sum_mul]
      have he2 : G₀.fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => if ω₀ (eMap.symm e) = true then 1 else 0) =
          ∑ pr, π pr * (if pr.2 (eMap.symm e) = true then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]; unfold fkExpect
        exact Finset.sum_congr rfl fun ω₂ _ => by
          dsimp only; rw [← hm2 ω₂, Finset.sum_mul]
      rw [he1, he2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun pr _ => ?_
      by_cases hp : 0 < π pr
      · have hle := hord pr.1 pr.2 hp (eMap.symm e)
        cases h1 : pr.1 (eMap.symm e) <;> cases h2 : pr.2 (eMap.symm e)
        · simp
        · simp
        · exact absurd (hle h1) (by simp [h2])
        · simp
      · have h0 : π pr = 0 := le_antisymm (not_lt.mp hp) (hnn pr)
        simp [h0]
    have hRHS_eq : (∑ e ∈ S_H, (G₀.fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => if ω₀ (eMap.symm e) = true then 1 else 0) -
        G₀.fkExpect freePartition p q (fun ω₀ => if ω₀ (eMap.symm e) = true then 1 else 0))) =
        ∑ pr, π pr * ∑ e ∈ S_H, (if pr.1 (eMap.symm e) ≠ pr.2 (eMap.symm e) then (1 : ℝ) else 0) := by
      calc _ = ∑ e ∈ S_H, ∑ pr, π pr * (if pr.1 (eMap.symm e) ≠ pr.2 (eMap.symm e) then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl hdiff_e
        _ = ∑ pr, ∑ e ∈ S_H, π pr * (if pr.1 (eMap.symm e) ≠ pr.2 (eMap.symm e) then (1 : ℝ) else 0) :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun pr _ => (Finset.mul_sum _ _ _).symm
    rw [hE1, hE2, ← Finset.sum_sub_distrib, hRHS_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun pr _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hnn pr)]
    refine mul_le_mul_of_nonneg_left ?_ (hnn pr)
    by_cases hsame : ∀ e ∈ S_H, pr.1 (eMap.symm e) = pr.2 (eMap.symm e)
    · have hiff := hA_loc (fun e => pr.1 (eMap.symm e)) (fun e => pr.2 (eMap.symm e)) hsame
      have hf_eq : fH (fun e => pr.2 (eMap.symm e)) = fH (fun e => pr.1 (eMap.symm e)) := by
        dsimp only [fH]; by_cases h : A (fun e => pr.1 (eMap.symm e))
        · rw [if_pos (hiff.mp h), if_pos h]
        · rw [if_neg (mt hiff.mpr h), if_neg h]
      rw [hf_eq, sub_self, abs_zero]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · push_neg at hsame; obtain ⟨e₀, he₀, hne⟩ := hsame
      have h1 : (1 : ℝ) ≤ ∑ e ∈ S_H, (if pr.1 (eMap.symm e) ≠ pr.2 (eMap.symm e) then (1 : ℝ) else 0) := by
        have hle := Finset.single_le_sum (f := fun e => if pr.1 (eMap.symm e) ≠ pr.2 (eMap.symm e) then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) he₀
        simpa [hne] using hle
      have habs : |fH (fun e => pr.2 (eMap.symm e)) - fH (fun e => pr.1 (eMap.symm e))| ≤ 1 := by
        dsimp only [fH]; split_ifs <;> norm_num
      exact habs.trans h1
  have hsum1 := G.sum_fkProb_eq_one ξ hp0.le hp1.le hq0
  have htower_fG := fkExpect_tower_exterior G ξ E₀ hp0 hp1 hq0 fG
  have hsp_eq : ∀ η ω₀, fG (spliceCfg E₀ ω₀ η) = fH (fun e => ω₀ (eMap.symm e)) := fun η ω₀ => by
    dsimp only [fG, fH, resG]
    have hres : (fun e => spliceCfg E₀ ω₀ η (eMap.symm e).1) = (fun e => ω₀ (eMap.symm e)) :=
      funext fun e => by dsimp only [spliceCfg]; rw [dif_pos (eMap.symm e).2]
    exact by
      by_cases h : A (fun e => ω₀ (eMap.symm e))
      · rw [if_pos (hres ▸ h), if_pos h]
      · rw [if_neg (by rwa [hres]), if_neg h]
  have htower_e : ∀ e ∈ S_H,
      G.fkExpect ξ p q (fun η => G₀.fkExpect (extPartition G ξ E₀ η) p q
        (fun ω₀ => if ω₀ (eMap.symm e) = true then 1 else 0)) =
      G.fkExpect ξ p q (fun ω => if ω (eMap.symm e).1 = true then 1 else 0) := by
    intro e _
    have ht := fkExpect_tower_exterior G ξ E₀ hp0 hp1 hq0 (fun ω => if ω (eMap.symm e).1 = true then 1 else 0)
    rw [ht]; congr 1; funext η; congr 1; funext ω₀
    have hval : spliceCfg E₀ ω₀ η (eMap.symm e).1 = ω₀ (eMap.symm e) := by
      dsimp only [spliceCfg]; rw [dif_pos (eMap.symm e).2]
    exact congrArg (fun b : Bool => if b = true then (1 : ℝ) else 0) hval.symm
  rw [hpG, hpH, htower_fG, ← hexp_free fH]
  have hsub_eq : G.fkExpect ξ p q (fun η => G₀.fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => fG (spliceCfg E₀ ω₀ η))) -
      G₀.fkExpect freePartition p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e))) =
      ∑ η, G.fkProb ξ p q η *
        (G₀.fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e))) -
         G₀.fkExpect freePartition p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e)))) := by
    have h1 : G.fkExpect ξ p q (fun η => G₀.fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => fG (spliceCfg E₀ ω₀ η))) =
        ∑ η, G.fkProb ξ p q η * G₀.fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e))) :=
      Finset.sum_congr rfl fun η _ => congrArg (G.fkProb ξ p q η * ·)
        (Finset.sum_congr rfl fun ω₀ _ => congrArg (G₀.fkProb (extPartition G ξ E₀ η) p q ω₀ * ·) (hsp_eq η ω₀))
    have h2 : G₀.fkExpect freePartition p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e))) =
        ∑ η, G.fkProb ξ p q η * G₀.fkExpect freePartition p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e))) := by
      rw [← Finset.sum_mul, hsum1, one_mul]
    calc G.fkExpect ξ p q (fun η => G₀.fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => fG (spliceCfg E₀ ω₀ η))) -
          G₀.fkExpect freePartition p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e)))
        = (∑ η, G.fkProb ξ p q η * G₀.fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e)))) -
          (∑ η, G.fkProb ξ p q η * G₀.fkExpect freePartition p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e)))) := by
          rw [h1, ← h2]
      _ = ∑ η, (G.fkProb ξ p q η * G₀.fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e))) -
                G.fkProb ξ p q η * G₀.fkExpect freePartition p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e)))) :=
          (Finset.sum_sub_distrib _ _).symm
      _ = _ := Finset.sum_congr rfl fun η _ => (mul_sub _ _ _).symm
  rw [hsub_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ η, |G.fkProb ξ p q η *
          (G₀.fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e))) -
           G₀.fkExpect freePartition p q (fun ω₀ => fH (fun e => ω₀ (eMap.symm e))))|
      ≤ ∑ η, G.fkProb ξ p q η *
          ∑ e ∈ S_H, (G₀.fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => if ω₀ (eMap.symm e) = true then 1 else 0) -
                      G₀.fkExpect freePartition p q (fun ω₀ => if ω₀ (eMap.symm e) = true then 1 else 0)) := by
        refine Finset.sum_le_sum fun η _ => ?_
        rw [abs_mul, abs_of_nonneg (G.fkProb_nonneg ξ hp0.le hp1.le hq0 η)]
        exact mul_le_mul_of_nonneg_left (hcond_abs η) (G.fkProb_nonneg ξ hp0.le hp1.le hq0 η)
    _ = ∑ e ∈ S_H, (G.fkExpect ξ p q (fun η => G₀.fkExpect (extPartition G ξ E₀ η) p q
            (fun ω₀ => if ω₀ (eMap.symm e) = true then 1 else 0)) -
          G₀.fkExpect freePartition p q (fun ω₀ => if ω₀ (eMap.symm e) = true then 1 else 0)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        unfold fkExpect; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    _ = _ := Finset.sum_congr rfl fun e he => by
        rw [htower_e e he, hexp_free (fun ω => if ω e = true then 1 else 0)]

/-- **Stochastic lower comparison to a free embedded subgraph**: for any increasing event `A`
on `H`, `H.fkEventProb freePartition p q A ≤ G.fkEventProb ξ p q (A ∘ res)`. -/
theorem fk_embed_free_le
    {V E V_H E_H : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [Fintype V_H] [Fintype E_H] [DecidableEq V_H] [DecidableEq E_H]
    (G : FinGraph V E) (ξ : Setoid V) (H : FinGraph V_H E_H)
    (E₀ : Finset E) (vEmb : V_H → V) (hv_inj : Function.Injective vEmb)
    (eMap : {e : E // e ∈ E₀} ≃ E_H)
    (hend : ∀ e : {e : E // e ∈ E₀},
      (G.src e.1 = vEmb (H.src (eMap e)) ∧ G.dst e.1 = vEmb (H.dst (eMap e))) ∨
      (G.src e.1 = vEmb (H.dst (eMap e)) ∧ G.dst e.1 = vEmb (H.src (eMap e))))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (f : Config E_H → ℝ) (hf_inc : IsIncreasing f) :
    H.fkExpect freePartition p q f ≤ G.fkExpect ξ p q (fun ω => f (fun e => ω (eMap.symm e).1)) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let G₀ := subEdgeGraph G E₀
  let imgV : Finset V := Finset.univ.image vEmb
  let C : ℕ := (Finset.univ \ imgV).card
  -- Same free-BC factorization, then `fk_mono bot_le` + `fkExpect_tower_exterior`!
  have htower := fkExpect_tower_exterior G ξ E₀ hp0 hp1 hq0 (fun ω => f (fun e => ω (eMap.symm e).1))
  rw [htower]
  have hsum1 := G.sum_fkProb_eq_one ξ hp0.le hp1.le hq0
  have hconn_free_iff : ∀ (ω₀ : Config {e : E // e ∈ E₀}) (u v : V_H),
      G₀.connRel freePartition ω₀ (vEmb u) (vEmb v) ↔
      H.connRel freePartition (fun e => ω₀ (eMap.symm e)) u v := by
    intro ω₀ u v; constructor
    · intro hr
      let P (a b : V) : Prop :=
        (a = b) ∨ (∃ (x y : V_H), a = vEmb x ∧ b = vEmb y ∧
          H.connRel freePartition (fun e => ω₀ (eMap.symm e)) x y)
      have hP : ∀ a b, G₀.connRel freePartition ω₀ a b → P a b := by
        intro a b hab; induction hab with
        | rel x y hxy =>
          rcases hxy with rfl | ⟨e, he, hends⟩
          · exact Or.inl rfl
          · have he' : (fun e => ω₀ (eMap.symm e)) (eMap e) = true := by simpa using he
            have hrelH : H.connRel freePartition (fun e => ω₀ (eMap.symm e)) (H.src (eMap e)) (H.dst (eMap e)) :=
              Relation.EqvGen.rel _ _ (Or.inr ⟨eMap e, he', Or.inl ⟨rfl, rfl⟩⟩)
            rcases hend e with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨_, _, hs, hd, hrelH⟩
            · exact Or.inr ⟨_, _, hd, hs, Relation.EqvGen.symm _ _ hrelH⟩
            · exact Or.inr ⟨_, _, hs, hd, Relation.EqvGen.symm _ _ hrelH⟩
            · exact Or.inr ⟨_, _, hd, hs, hrelH⟩
        | refl _ => exact Or.inl rfl
        | symm _ _ _ ih =>
          rcases ih with rfl | ⟨x, y, hx, hy, hxy⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨y, x, hy, hx, Relation.EqvGen.symm _ _ hxy⟩
        | trans _ _ _ _ _ ih1 ih2 =>
          rcases ih1 with rfl | ⟨x, y, hx, hy, h1⟩
          · exact ih2
          · rcases ih2 with rfl | ⟨y', z, hy', hz, h2⟩
            · exact Or.inr ⟨x, y, hx, hy, h1⟩
            · have hy_eq : y = y' := hv_inj (hy.symm.trans hy')
              subst hy_eq; exact Or.inr ⟨x, z, hx, hz, Relation.EqvGen.trans _ _ _ h1 h2⟩
      rcases hP (vEmb u) (vEmb v) hr with heq | ⟨x, y, hx, hy, hxy⟩
      · rw [hv_inj heq]; exact Relation.EqvGen.refl _
      · rw [hv_inj hx, hv_inj hy]; exact hxy
    · intro hr; induction hr with
      | rel x y hxy =>
        rcases hxy with rfl | ⟨e, he, hends⟩
        · exact Relation.EqvGen.refl _
        · have he0 : ω₀ (eMap.symm e) = true := he
          have hs_e := hend (eMap.symm e)
          rw [eMap.apply_symm_apply] at hs_e
          rcases hs_e with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e, he0, Or.inl ⟨hs, hd⟩⟩)
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e, he0, Or.inr ⟨hs, hd⟩⟩)
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e, he0, Or.inr ⟨hs, hd⟩⟩)
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e, he0, Or.inl ⟨hs, hd⟩⟩)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hcomp_free : ∀ ω₀ : Config {e : E // e ∈ E₀},
      G₀.compCount freePartition ω₀ = H.compCount freePartition (fun e => ω₀ (eMap.symm e)) + C := by
    intro ω₀
    classical
    let cG := G₀.connSetoid freePartition ω₀
    let cH := H.connSetoid freePartition (fun e => ω₀ (eMap.symm e))
    have hout_iso : ∀ a b : V, a ∉ imgV → (G₀.connRel freePartition ω₀ a b ↔ a = b) := by
      intro a b ha; constructor
      · intro hr
        let P (x y : V) : Prop := (x ∉ imgV → x = y) ∧ (y ∉ imgV → x = y)
        have hP : ∀ x y, G₀.connRel freePartition ω₀ x y → P x y := by
          intro x y h; induction h with
          | rel u v huv =>
            rcases huv with rfl | ⟨e, _, hends⟩
            · exact ⟨fun _ => rfl, fun _ => rfl⟩
            · rcases hend e with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨fun h => (h (hs ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim,
                       fun h => (h (hd ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim⟩
              · exact ⟨fun h => (h (hd ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim,
                       fun h => (h (hs ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim⟩
              · exact ⟨fun h => (h (hs ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim,
                       fun h => (h (hd ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim⟩
              · exact ⟨fun h => (h (hd ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim,
                       fun h => (h (hs ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim⟩
          | refl _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
          | symm _ _ _ ih => exact ⟨fun h => (ih.2 h).symm, fun h => (ih.1 h).symm⟩
          | trans _ _ _ _ _ ih1 ih2 =>
            exact ⟨fun h => (ih1.1 h).trans (ih2.1 ((ih1.1 h) ▸ h)),
                   fun h => (ih1.2 ((ih2.2 h) ▸ h)).trans (ih2.2 h)⟩
        exact (hP a b hr).1 ha
      · intro h; rw [h]; exact Relation.EqvGen.refl _
    let fBij : Quotient cH ⊕ {x : V // x ∈ Finset.univ \ imgV} → Quotient cG :=
      Sum.elim
        (Quotient.lift (fun u => Quotient.mk cG (vEmb u))
          (fun a b h => Quotient.sound ((hconn_free_iff ω₀ a b).mpr h)))
        (fun x => Quotient.mk cG x.1)
    have hbij : Function.Bijective fBij := by
      constructor
      · rintro (a | x) (b | y) hab
        · congr 1; refine Quotient.inductionOn₂ a b (fun u v huv => ?_) hab
          exact Quotient.sound ((hconn_free_iff ω₀ u v).mp (Quotient.exact huv))
        · exfalso
          have hy_out : y.1 ∉ imgV := (Finset.mem_sdiff.mp y.2).2
          have hEq : ∃ u, vEmb u = y.1 := Quotient.inductionOn a (fun u h =>
            ⟨u, ((hout_iso y.1 (vEmb u) hy_out).mp (Relation.EqvGen.symm _ _ (Quotient.exact h))).symm⟩) hab
          obtain ⟨u, hu⟩ := hEq; exact hy_out (hu ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · exfalso
          have hx_out : x.1 ∉ imgV := (Finset.mem_sdiff.mp x.2).2
          have hEq : ∃ v, x.1 = vEmb v := Quotient.inductionOn b (fun v h =>
            ⟨v, (hout_iso x.1 (vEmb v) hx_out).mp (Quotient.exact h)⟩) hab
          obtain ⟨v, hv⟩ := hEq; exact hx_out (hv ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · congr 1; apply Subtype.ext
          exact (hout_iso x.1 y.1 (Finset.mem_sdiff.mp x.2).2).mp (Quotient.exact hab)
      · intro qv; refine Quotient.inductionOn qv fun v => ?_
        by_cases hv : v ∈ imgV
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
          exact ⟨Sum.inl (Quotient.mk cH u), rfl⟩
        · exact ⟨Sum.inr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩, rfl⟩
    unfold compCount
    letI : Fintype {x : V // x ∈ Finset.univ \ imgV} := Finset.Subtype.fintype (Finset.univ \ imgV)
    convert
      (show Fintype.card (Quotient cG) = Fintype.card (Quotient cH) + C from by
        calc Fintype.card (Quotient cG)
            = Fintype.card (Quotient cH ⊕ {x : V // x ∈ Finset.univ \ imgV}) :=
              Fintype.card_congr (Equiv.ofBijective fBij hbij).symm
          _ = Fintype.card (Quotient cH) + Fintype.card {x : V // x ∈ Finset.univ \ imgV} :=
              Fintype.card_sum
          _ = Fintype.card (Quotient cH) + C := by
              congr 1; exact Fintype.card_coe (Finset.univ \ imgV))
  have hexp_free : G₀.fkExpect freePartition p q (fun ω₀ => f (fun e => ω₀ (eMap.symm e))) =
      H.fkExpect freePartition p q f := by
    have hwt : ∀ ω₀ : Config {e : E // e ∈ E₀},
        G₀.fkWeight freePartition p q ω₀ = q ^ C * H.fkWeight freePartition p q (fun e => ω₀ (eMap.symm e)) := by
      intro ω₀
      have ho : openCount ω₀ = openCount (fun e => ω₀ (eMap.symm e)) := by
        unfold openCount
        refine Finset.card_bij (fun e _ => eMap e)
          (fun e he => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; simpa using he)
          (fun _ _ _ _ h => eMap.injective h)
          (fun e he => ⟨eMap.symm e, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he,
            eMap.apply_symm_apply e⟩)
      have hc : closedCount ω₀ = closedCount (fun e => ω₀ (eMap.symm e)) := by
        have h1 := openCount_add_closedCount ω₀
        have h2 := openCount_add_closedCount (fun e => ω₀ (eMap.symm e))
        have hcard : Fintype.card {e : E // e ∈ E₀} = Fintype.card E_H := Fintype.card_congr eMap
        omega
      unfold fkWeight; rw [hcomp_free ω₀, ho, hc, pow_add]; ring
    have hZ : G₀.fkZ freePartition p q = q ^ C * H.fkZ freePartition p q := by
      unfold fkZ; rw [Finset.mul_sum]
      refine Finset.sum_bij (fun ω₀ _ => fun e => ω₀ (eMap.symm e))
        (fun _ _ => Finset.mem_univ _)
        (fun ω₁ _ ω₂ _ h => by funext e; simpa using congrFun h (eMap e))
        (fun ω₁ _ => ⟨fun e => ω₁ (eMap e), Finset.mem_univ _, by funext e; simp⟩)
        (fun ω₀ _ => hwt ω₀)
    have hqC_ne : q ^ C ≠ 0 := by positivity
    unfold fkExpect fkProb; rw [hZ]
    refine Finset.sum_bij (fun ω₀ _ => fun e => ω₀ (eMap.symm e))
      (fun _ _ => Finset.mem_univ _)
      (fun ω₁ _ ω₂ _ h => by funext e; simpa using congrFun h (eMap e))
      (fun ω₁ _ => ⟨fun e => ω₁ (eMap e), Finset.mem_univ _, by funext e; simp⟩)
      (fun ω₀ _ => by rw [hwt ω₀, mul_div_mul_left _ _ hqC_ne])
  calc H.fkExpect freePartition p q f
      = ∑ η, G.fkProb ξ p q η * G₀.fkExpect freePartition p q (fun ω₀ => f (fun e => ω₀ (eMap.symm e))) := by
        rw [← Finset.sum_mul, hsum1, one_mul, hexp_free]
    _ ≤ ∑ η, G.fkProb ξ p q η * G₀.fkExpect (extPartition G ξ E₀ η) p q
          (fun ω₀ => f (fun e => spliceCfg E₀ ω₀ η (eMap.symm e).1)) := by
        refine Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left ?_ (G.fkProb_nonneg ξ hp0.le hp1.le hq0 η)
        have hsp : (fun ω₀ => f (fun e => spliceCfg E₀ ω₀ η (eMap.symm e).1)) =
            (fun ω₀ => f (fun e => ω₀ (eMap.symm e))) :=
          funext fun ω₀ => congrArg f (funext fun e => by dsimp only [spliceCfg]; rw [dite_eq_left (eMap.symm e).2])
        rw [hsp]
        exact G₀.fk_mono (bot_le : freePartition ≤ extPartition G ξ E₀ η) hp0.le le_rfl hp1.le hq
          (fun _ _ hle => hf_inc _ _ fun e he => hle (eMap.symm e) he)

/-! ### 2. Torus Edge Embedding for `Box d R ↪ torusGraph d M` (`R < M`) -/

/-- Image of an edge `e ∈ inducedEdges (Box d R)` in `torusGraph d M` (`R ≤ M`). -/
def edgeToTorus {d R M : ℕ} (hRM : R ≤ M) (e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R)}) :
    TorusSite d M × Fin d :=
  (boxToTorus hRM ⟨e.1.1, (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1⟩, e.1.2)

lemma edgeToTorus_injective {d R M : ℕ} (hRM : R ≤ M) :
    Function.Injective (edgeToTorus (d := d) hRM) := by
  intro e₁ e₂ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have hv := boxToTorus_injective hRM h1
  exact Subtype.ext (Prod.ext (congrArg Subtype.val hv) h2)

lemma edgeToTorus_endpoints {d R M : ℕ} (hRM : R ≤ M)
    (e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R)}) :
    (torusGraph d M).src (edgeToTorus hRM e) = boxToTorus hRM ((regionGraph (Box d R)).src e) ∧
    (torusGraph d M).dst (edgeToTorus hRM e) = boxToTorus hRM ((regionGraph (Box d R)).dst e) := by
  refine ⟨rfl, ?_⟩
  funext i; apply Fin.ext
  change ↑(Function.update (boxToTorus hRM ⟨e.1.1, _⟩) e.1.2
    ⟨(↑(boxToTorus hRM ⟨e.1.1, _⟩ e.1.2) + 1) % (2 * M + 1), _⟩ i) =
    (stepPos e.1.1 e.1.2 i + (M : ℤ)).toNat
  by_cases hi : i = e.1.2
  · subst hi; rw [Function.update_self]
    have h1 := mem_Box_iff.mp (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1 e.1.2
    have h2 := mem_Box_iff.mp (Finset.mem_filter.mp e.2).2 e.1.2
    dsimp only [stepPos, boxToTorus] at h2 ⊢; rw [Function.update_self] at h2 ⊢
    have hlt : (e.1.1 e.1.2 + (M : ℤ)).toNat + 1 < 2 * M + 1 := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [Function.update_of_ne hi]
    dsimp only [stepPos, boxToTorus]; rw [Function.update_of_ne hi]

/-- Edge subset of `torusGraph d M` corresponding to `inducedEdges (Box d R)`. -/
def torusBoxEdges {d R M : ℕ} (hRM : R ≤ M) : Finset (TorusSite d M × Fin d) :=
  Finset.univ.image (edgeToTorus hRM)

/-- Equivalence between `torusBoxEdges hRM` and `inducedEdges (Box d R)`. -/
noncomputable def torusBoxEdgeEquiv {d R M : ℕ} (hRM : R ≤ M) :
    {e : TorusSite d M × Fin d // e ∈ torusBoxEdges hRM} ≃
    {e : LatticeEdge d // e ∈ inducedEdges (Box d R)} :=
  (Equiv.ofBijective
    (fun e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R)} =>
      (⟨edgeToTorus hRM e, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ :
        {e : TorusSite d M × Fin d // e ∈ torusBoxEdges hRM}))
    ⟨fun _ _ h => edgeToTorus_injective hRM (congrArg Subtype.val h),
     fun ⟨_, h⟩ => by
       obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
       exact ⟨e, Subtype.ext he⟩⟩).symm

/-- **Torus arbitrary-event comparison to free `B_{r+S}`**: for `r + S ≤ M`, `S ≥ 1`, and ANY
event `A` supported on `inducedEdges (Box d r)`,
`|φ_{𝕋_M}(A) - φ^0_{B_{r+S}}(A)| ≤ |E(B_r)| * disc hd S p q` (whenever `E_{𝕋_M}[ω_e] ≤ E^1_{B_{r+S}}[ω_e]`). -/
theorem torus_any_event_diff_free {d r S M : ℕ} (hd : 0 < d) (hS : 1 ≤ S) (hM : r + S ≤ M)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (A : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d r)} → Prop)
    (hT_edge_le : ∀ e : {e : LatticeEdge d // e ∈ inducedEdges (Box d r)},
      let eB : {e : LatticeEdge d // e ∈ inducedEdges (Box d (r + S))} :=
        ⟨e.1, by
          rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (by omega) h1, h2⟩,
            Box_subset_Box_lat (by omega) hd'⟩⟩
      (torusGraph d M).fkExpect freePartition p q (fun ω => if ω (edgeToTorus hM eB) = true then 1 else 0) ≤
      (regionGraph (Box d (r + S))).fkExpect (wiredPartition (Box d (r + S))) p q
        (fun ω => if ω eB = true then 1 else 0)) :
    let resB (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d (r + S))}) :
        Config {e : LatticeEdge d // e ∈ inducedEdges (Box d r)} :=
      fun e => ω ⟨e.1, by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (by omega) h1, h2⟩,
          Box_subset_Box_lat (by omega) hd'⟩⟩
    |(torusGraph d M).fkEventProb freePartition p q
        (fun ω => A (resB (fun e => ω ((torusBoxEdgeEquiv hM).symm e).1))) -
     (regionGraph (Box d (r + S))).fkEventProb freePartition p q (fun ω => A (resB ω))| ≤
    ((inducedEdges (Box d r)).card : ℝ) * disc hd S p q := by
  intro resB
  let S_H : Finset {e : LatticeEdge d // e ∈ inducedEdges (Box d (r + S))} :=
    Finset.univ.filter fun e => e.1 ∈ inducedEdges (Box d r)
  have h := fk_embed_any_event_diff_free (torusGraph d M) freePartition (regionGraph (Box d (r + S)))
    (torusBoxEdges hM) (boxToTorus hM) (boxToTorus_injective hM) (torusBoxEdgeEquiv hM)
    (fun e => Or.inl (by
      have he := edgeToTorus_endpoints hM (torusBoxEdgeEquiv hM e)
      have hinv : edgeToTorus hM (torusBoxEdgeEquiv hM e) = e.1 :=
        congrArg Subtype.val ((torusBoxEdgeEquiv hM).symm_apply_apply e)
      rwa [hinv] at he))
    hp0 hp1 hq S_H (fun ω => A (resB ω))
    (fun ω₁ ω₂ hEq => by
      have : resB ω₁ = resB ω₂ := funext fun e =>
        hEq _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
      rw [this])
  refine h.trans ?_
  have hcard : S_H.card = (inducedEdges (Box d r)).card :=
    Finset.card_bij (fun e _ => e.1) (fun e he => (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ he => Subtype.ext he) (fun e he => ⟨⟨e, by
        rcases Finset.mem_filter.mp he with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (by omega) h1, h2⟩,
          Box_subset_Box_lat (by omega) hd'⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
  calc _ ≤ ∑ _e ∈ S_H, disc hd S p q := Finset.sum_le_sum fun e he => by
          have he_sym : ((torusBoxEdgeEquiv hM).symm e).1 = edgeToTorus hM e := rfl
          rw [he_sym]
          have h1 := hT_edge_le ⟨e.1, (Finset.mem_filter.mp he).2⟩
          have h2 := (fk_box_edge_sandwich hd hS (Finset.Subset.refl _) freePartition
            (fun _ _ h => by change _ = _ at h; exact Or.inl h) hp0 hp1 hq e.1 (Finset.mem_filter.mp he).2).2.2
          linarith
    _ = (S_H.card : ℝ) * disc hd S p q := by simp
    _ = ((inducedEdges (Box d r)).card : ℝ) * disc hd S p q := by rw [hcard]

/-- Single-edge upper bound comparing periodic torus `𝕋_M` to wired `B_R` (`R ≤ M`).
Every torus edge outside `torusBoxEdges hRM` incident to `boxToTorus(B_R)` hits `boxToTorus(∂B_R)`. -/
theorem torus_edge_le_wired {d R M : ℕ} (hd : 0 < d) (hRM : R ≤ M)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R)}) :
    (torusGraph d M).fkExpect freePartition p q
        (fun ω => if ω (edgeToTorus hRM e) = true then 1 else 0) ≤
    (regionGraph (Box d R)).fkExpect (wiredPartition (Box d R)) p q
        (fun ω => if ω e = true then 1 else 0) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let E₀ := torusBoxEdges (d := d) hRM
  let eMap := torusBoxEdgeEquiv (d := d) hRM
  let G := torusGraph d M
  let G₀ := subEdgeGraph G E₀
  let imgV : Finset (TorusSite d M) := Finset.univ.image (boxToTorus (d := d) hRM)
  let bdyImg : Finset (TorusSite d M) :=
    (Finset.univ.filter fun x : {x : Site d // x ∈ Box d R} => x.1 ∈ innerBoundary (Box d R)).image
      (boxToTorus (d := d) hRM)
  have hstep_bdy : ∀ (f : TorusSite d M × Fin d), f ∉ E₀ →
      (G.src f ∈ imgV → G.src f ∈ bdyImg) ∧ (G.dst f ∈ imgV → G.dst f ∈ bdyImg) := by
    intro ⟨u, i⟩ hf_out
    constructor
    · intro hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      have hxB : x.1 ∈ Box d R := x.2
      by_contra hnb
      have hlt : x.1 i < (R : ℤ) := by
        by_contra hge; push Not at hge
        have heq : x.1 i = (R : ℤ) := le_antisymm (mem_Box_iff.mp hxB i).2 hge
        exact hnb (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, mem_innerBoundary_Box_iff.mpr ⟨hxB, i, Or.inl heq⟩⟩, rfl⟩)
      have hst_mem : stepPos x.1 i ∈ Box d R := mem_Box_iff.mpr fun j => by
        dsimp only [stepPos]
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; have := mem_Box_iff.mp hxB j; omega
        · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp hxB j
      have he_in : ((x.1, i) : LatticeEdge d) ∈ inducedEdges (Box d R) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, Finset.mem_univ _⟩, hst_mem⟩
      exact hf_out (Finset.mem_image.mpr ⟨⟨(x.1, i), he_in⟩, Finset.mem_univ _, rfl⟩)
    · intro hv
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hv
      have hyB : y.1 ∈ Box d R := y.2
      by_contra hnb
      have hgt : -(R : ℤ) < y.1 i := by
        by_contra hle; push Not at hle
        have heq : y.1 i = -(R : ℤ) := le_antisymm hle (mem_Box_iff.mp hyB i).1
        have hmem : G.dst (u, i) ∈ bdyImg := by
          rw [← hy]
          exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, mem_innerBoundary_Box_iff.mpr ⟨hyB, i, Or.inr heq⟩⟩, rfl⟩
        exact hnb hmem
      let x' : Site d := Function.update y.1 i (y.1 i - 1)
      have hx'B : x' ∈ Box d R := mem_Box_iff.mpr fun j => by
        dsimp only [x']
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; have := mem_Box_iff.mp hyB j; omega
        · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp hyB j
      have hstep_eq : stepPos x' i = y.1 := by
        funext j; dsimp only [stepPos, x']
        by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      have he_in : ((x', i) : LatticeEdge d) ∈ inducedEdges (Box d R) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx'B, Finset.mem_univ _⟩, hstep_eq.symm ▸ hyB⟩
      have hdst_eq : G.dst (edgeToTorus hRM ⟨(x', i), he_in⟩) = G.dst (u, i) := by
        have hp' := (edgeToTorus_endpoints hRM ⟨(x', i), he_in⟩).2
        rw [hp', ← hy]; congr 1; exact Subtype.ext hstep_eq
      have hu_eq : boxToTorus hRM ⟨x', hx'B⟩ = u := by
        funext j; apply Fin.ext
        have hj_dst := congrArg Fin.val (congrFun hdst_eq j)
        change ((Function.update (boxToTorus hRM ⟨x', hx'B⟩) i
          ⟨(↑(boxToTorus hRM ⟨x', hx'B⟩ i) + 1) % (2 * M + 1), _⟩ j).val) =
          ((Function.update u i ⟨(↑(u i) + 1) % (2 * M + 1), _⟩ j).val) at hj_dst
        by_cases hj : j = i
        · subst hj; rw [Function.update_self, Function.update_self] at hj_dst
          dsimp only at hj_dst
          set a := (boxToTorus hRM ⟨x', hx'B⟩ j).val
          set b := (u j).val
          have ha : a < 2 * M + 1 := (boxToTorus hRM ⟨x', hx'B⟩ j).isLt
          have hb : b < 2 * M + 1 := (u j).isLt
          by_cases h1 : a + 1 < 2 * M + 1 <;> by_cases h2 : b + 1 < 2 * M + 1
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hj_dst; omega
          · rw [Nat.mod_eq_of_lt h1, show b + 1 = 2 * M + 1 by omega, Nat.mod_self] at hj_dst; omega
          · rw [show a + 1 = 2 * M + 1 by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hj_dst; omega
          · omega
        · rw [Function.update_of_ne hj, Function.update_of_ne hj] at hj_dst; exact hj_dst
      exact hf_out (Finset.mem_image.mpr ⟨⟨(x', i), he_in⟩, Finset.mem_univ _,
        Prod.ext hu_eq rfl⟩)
  have hmem_bdy_img : ∀ v, v ∈ bdyImg → v ∈ imgV := fun v hv => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  let outOrBdy (a : TorusSite d M) : Prop := a ∉ imgV ∨ a ∈ bdyImg
  let ξ_top : Setoid (TorusSite d M) :=
    { r := fun a b => a = b ∨ (outOrBdy a ∧ outOrBdy b)
      iseqv := ⟨fun _ => Or.inl rfl,
        fun h => by rcases h with rfl | ⟨ha, hb⟩; exact Or.inl rfl; exact Or.inr ⟨hb, ha⟩,
        fun h1 h2 => by
          rcases h1 with rfl | ⟨ha, _⟩
          · exact h2
          · rcases h2 with rfl | ⟨_, hc⟩
            · exact Or.inr ⟨ha, by assumption⟩
            · exact Or.inr ⟨ha, hc⟩⟩ }
  -- A fixed boundary site in `Box d R`.
  let b₀_site : Site d := Function.update (0 : Site d) ⟨0, hd⟩ (R : ℤ)
  have hb₀_box : b₀_site ∈ Box d R := mem_Box_iff.mpr fun j => by
    dsimp only [b₀_site]
    by_cases hj : j = ⟨0, hd⟩
    · subst hj; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hj]; simp
  have hb₀_bdy : b₀_site ∈ innerBoundary (Box d R) :=
    mem_innerBoundary_Box_iff.mpr ⟨hb₀_box, ⟨0, hd⟩, Or.inl (by dsimp only [b₀_site]; rw [Function.update_self])⟩
  have hb₀_img : boxToTorus hRM ⟨b₀_site, hb₀_box⟩ ∈ bdyImg :=
    Finset.mem_image.mpr ⟨⟨b₀_site, hb₀_box⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀_bdy⟩, rfl⟩
  -- For any `η`, `extPartition G freePartition E₀ η ≤ ξ_top`.
  have hle_top : ∀ η, extPartition G freePartition E₀ η ≤ ξ_top := by
    intro η a b hab
    change G.connRel freePartition (fun f => if f ∈ E₀ then false else η f) a b at hab
    induction hab with
    | rel u v huv =>
      rcases huv with rfl | ⟨f, hf, hend⟩
      · exact Or.inl rfl
      · have hf_out : f ∉ E₀ := fun hm => by simp [hm] at hf
        have ⟨hs, hd'⟩ := hstep_bdy f hf_out
        have hu : outOrBdy (G.src f) := by
          by_cases h : G.src f ∈ imgV; exact Or.inr (hs h); exact Or.inl h
        have hv : outOrBdy (G.dst f) := by
          by_cases h : G.dst f ∈ imgV; exact Or.inr (hd' h); exact Or.inl h
        rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨hu, hv⟩
        · exact Or.inr ⟨hv, hu⟩
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih => exact ξ_top.symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact ξ_top.trans ih1 ih2
  -- Show `G₀.compCount ξ_top ω₀ = (regionGraph (Box d R)).compCount wiredPartition (ω₀ ∘ eMap.symm)`.
  have hcomp_top : ∀ ω₀ : Config {f : TorusSite d M × Fin d // f ∈ E₀},
      G₀.compCount ξ_top ω₀ =
      (regionGraph (Box d R)).compCount (wiredPartition (Box d R)) (fun e' => ω₀ (eMap.symm e')) := by
    intro ω₀
    let ωH : Config {e' : LatticeEdge d // e' ∈ inducedEdges (Box d R)} := fun e' => ω₀ (eMap.symm e')
    let cG := G₀.connSetoid ξ_top ω₀
    let cH := (regionGraph (Box d R)).connSetoid (wiredPartition (Box d R)) ωH
    have hmap_fwd : ∀ x y : {x : Site d // x ∈ Box d R},
        (regionGraph (Box d R)).connRel (wiredPartition (Box d R)) ωH x y →
        G₀.connRel ξ_top ω₀ (boxToTorus hRM x) (boxToTorus hRM y) := by
      intro x y hr; induction hr with
      | rel u v huv =>
        rcases huv with hw | ⟨e', he', hend⟩
        · rcases hw with rfl | ⟨hu, hv⟩
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr
              ⟨Or.inr (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩),
               Or.inr (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)⟩))
        · have hp' := edgeToTorus_endpoints hRM e'
          have hinv : edgeToTorus hRM e' = (eMap.symm e').1 := rfl
          rw [hinv] at hp'
          rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e', he', Or.inl ⟨h1 ▸ hp'.1, h2 ▸ hp'.2⟩⟩)
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e', he', Or.inr ⟨h1 ▸ hp'.1, h2 ▸ hp'.2⟩⟩)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    -- Collapse map `proj : TorusSite d M → {x : Site d // x ∈ Box d R}` sending `univ \ imgV` to `b₀`.
    let proj (a : TorusSite d M) : {x : Site d // x ∈ Box d R} :=
      if h : a ∈ imgV then (Finset.mem_image.mp h).choose else ⟨b₀_site, hb₀_box⟩
    have hproj_box : ∀ x : {x : Site d // x ∈ Box d R}, proj (boxToTorus hRM x) = x := by
      intro x
      have hx : boxToTorus hRM x ∈ imgV := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      dsimp only [proj]; rw [dite_eq_left hx]
      exact boxToTorus_injective hRM (Finset.mem_image.mp hx).choose_spec.2
    have hproj_out : ∀ a : TorusSite d M, outOrBdy a →
        (proj a).1 ∈ innerBoundary (Box d R) := by
      intro a ha
      by_cases h : a ∈ imgV
      · rcases ha with hnot | hbdy
        · exact (hnot h).elim
        · dsimp only [proj]; rw [dite_eq_left h]
          obtain ⟨bx, hbx_f, hbx⟩ := Finset.mem_image.mp hbdy
          have hchoose : boxToTorus hRM (Finset.mem_image.mp h).choose = a :=
            (Finset.mem_image.mp h).choose_spec.2
          have heq := boxToTorus_injective hRM (hchoose.trans hbx.symm)
          exact (congrArg Subtype.val heq) ▸ (Finset.mem_filter.mp hbx_f).2
      · dsimp only [proj]; rw [dite_eq_right h]; exact hb₀_bdy
    have hmap_bwd : ∀ a b : TorusSite d M,
        G₀.connRel ξ_top ω₀ a b →
        (regionGraph (Box d R)).connRel (wiredPartition (Box d R)) ωH (proj a) (proj b) := by
      intro a b hr; induction hr with
      | rel u v huv =>
        rcases huv with hξ | ⟨f, hf, hend⟩
        · rcases hξ with rfl | ⟨hu, hv⟩
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨hproj_out u hu, hproj_out v hv⟩))
        · have hp' := edgeToTorus_endpoints hRM (eMap f)
          have hinv : edgeToTorus hRM (eMap f) = f.1 := congrArg Subtype.val (eMap.symm_apply_apply f)
          rw [hinv] at hp'
          have hfe : ωH (eMap f) = true := by dsimp only [ωH]; simpa using hf
          rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hu : proj u = (regionGraph (Box d R)).src (eMap f) := by
              rw [← h1]; change proj (G.src f.1) = _; rw [hp'.1, hproj_box]
            have hv : proj v = (regionGraph (Box d R)).dst (eMap f) := by
              rw [← h2]; change proj (G.dst f.1) = _; rw [hp'.2, hproj_box]
            exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap f, hfe, Or.inl ⟨hu.symm, hv.symm⟩⟩)
          · have hu : proj u = (regionGraph (Box d R)).dst (eMap f) := by
              rw [← h2]; change proj (G.dst f.1) = _; rw [hp'.2, hproj_box]
            have hv : proj v = (regionGraph (Box d R)).src (eMap f) := by
              rw [← h1]; change proj (G.src f.1) = _; rw [hp'.1, hproj_box]
            exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap f, hfe, Or.inr ⟨hv.symm, hu.symm⟩⟩)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hproj_rel : ∀ a : TorusSite d M, G₀.connRel ξ_top ω₀ (boxToTorus hRM (proj a)) a := by
      intro a
      by_cases h : a ∈ imgV
      · dsimp only [proj]; rw [dite_eq_left h]
        rw [(Finset.mem_image.mp h).choose_spec.2]; exact Relation.EqvGen.refl _
      · dsimp only [proj]; rw [dite_eq_right h]
        exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨Or.inr hb₀_img, Or.inl h⟩))
    let fE : Quotient cH ≃ Quotient cG :=
      { toFun := Quotient.lift (fun x => Quotient.mk cG (boxToTorus hRM x))
          (fun x y h => Quotient.sound (hmap_fwd x y h))
        invFun := Quotient.lift (fun a => Quotient.mk cH (proj a))
          (fun a b h => Quotient.sound (hmap_bwd a b h))
        left_inv := fun qx => Quotient.inductionOn qx fun x => by
          change Quotient.mk cH (proj (boxToTorus hRM x)) = Quotient.mk cH x
          rw [hproj_box]
        right_inv := fun qa => Quotient.inductionOn qa fun a => by
          exact Quotient.sound (hproj_rel a) }
    unfold compCount
    convert Fintype.card_congr fE.symm
  have hexp_top : G₀.fkExpect ξ_top p q (fun ω₀ => if ω₀ (eMap.symm e) = true then 1 else 0) =
      (regionGraph (Box d R)).fkExpect (wiredPartition (Box d R)) p q
        (fun ω => if ω e = true then 1 else 0) := by
    have hwt : ∀ ω₀ : Config {f : TorusSite d M × Fin d // f ∈ E₀},
        G₀.fkWeight ξ_top p q ω₀ =
        (regionGraph (Box d R)).fkWeight (wiredPartition (Box d R)) p q (fun e' => ω₀ (eMap.symm e')) := by
      intro ω₀
      have ho : openCount ω₀ = openCount (fun e' => ω₀ (eMap.symm e')) := by
        unfold openCount
        refine Finset.card_bij (fun f _ => eMap f)
          (fun f hf => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢; simpa using hf)
          (fun _ _ _ _ h => eMap.injective h)
          (fun e' he' => ⟨eMap.symm e', by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢; exact he',
            eMap.apply_symm_apply e'⟩)
      have hc : closedCount ω₀ = closedCount (fun e' => ω₀ (eMap.symm e')) := by
        have h1 := openCount_add_closedCount ω₀
        have h2 := openCount_add_closedCount (fun e' => ω₀ (eMap.symm e'))
        have hcard : Fintype.card {f : TorusSite d M × Fin d // f ∈ E₀} =
            Fintype.card {e' : LatticeEdge d // e' ∈ inducedEdges (Box d R)} := Fintype.card_congr eMap
        omega
      unfold fkWeight; rw [hcomp_top ω₀, ho, hc]
    have hZ : G₀.fkZ ξ_top p q = (regionGraph (Box d R)).fkZ (wiredPartition (Box d R)) p q := by
      unfold fkZ
      refine Finset.sum_bij (fun ω₀ _ => fun e' => ω₀ (eMap.symm e'))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => by funext f; simpa using congrFun h (eMap f))
        (fun ω₁ _ => ⟨fun f => ω₁ (eMap f), Finset.mem_univ _, by funext e'; simp⟩)
        (fun ω₀ _ => hwt ω₀)
    unfold fkExpect fkProb; rw [hZ]
    refine Finset.sum_bij (fun ω₀ _ => fun e' => ω₀ (eMap.symm e'))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => by funext f; simpa using congrFun h (eMap f))
      (fun ω₁ _ => ⟨fun f => ω₁ (eMap f), Finset.mem_univ _, by funext e'; simp⟩)
      (fun ω₀ _ => by rw [hwt ω₀])
  have hsum1 := G.sum_fkProb_eq_one freePartition hp0.le hp1.le hq0
  have htower := fkExpect_tower_exterior G freePartition E₀ hp0 hp1 hq0
    (fun ω => if ω (edgeToTorus hRM e) = true then 1 else 0)
  rw [htower]
  calc ∑ η, G.fkProb freePartition p q η *
          G₀.fkExpect (extPartition G freePartition E₀ η) p q
            (fun ω₀ => if spliceCfg E₀ ω₀ η (edgeToTorus hRM e) = true then 1 else 0)
      ≤ ∑ η, G.fkProb freePartition p q η *
          G₀.fkExpect ξ_top p q (fun ω₀ => if ω₀ (eMap.symm e) = true then 1 else 0) := by
        refine Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left ?_
          (G.fkProb_nonneg freePartition hp0.le hp1.le hq0 η)
        have hsp : (fun ω₀ => if spliceCfg E₀ ω₀ η (edgeToTorus hRM e) = true then (1 : ℝ) else 0) =
            (fun ω₀ => if ω₀ (eMap.symm e) = true then 1 else 0) := funext fun ω₀ => by
          have he_mem : edgeToTorus hRM e ∈ E₀ := (eMap.symm e).2
          have hval : spliceCfg E₀ ω₀ η (edgeToTorus hRM e) = ω₀ (eMap.symm e) := by
            dsimp only [spliceCfg]; rw [dite_eq_left he_mem]; rfl
          rw [hval]
        rw [hsp]
        exact G₀.fk_mono (hle_top η) hp0.le le_rfl hp1.le hq (fun ω₁ ω₂ hle => by
          by_cases h1 : ω₁ (eMap.symm e) = true
          · rw [ite_eq_left h1, ite_eq_left (hle _ h1)]
          · rw [ite_eq_right h1]; split_ifs <;> norm_num)
    _ = (regionGraph (Box d R)).fkExpect (wiredPartition (Box d R)) p q
          (fun ω => if ω e = true then 1 else 0) := by
        rw [← Finset.sum_mul, hsum1, one_mul, hexp_top]

/-- Unconditional torus arbitrary-event comparison to free `B_{r+S}` (no `hT_edge_le` assumption). -/
theorem torus_any_event_diff_free_auto {d r S M : ℕ} (hd : 0 < d) (hS : 1 ≤ S) (hM : r + S ≤ M)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (A : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d r)} → Prop) :
    let resB (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d (r + S))}) :
        Config {e : LatticeEdge d // e ∈ inducedEdges (Box d r)} :=
      fun e => ω ⟨e.1, by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (by omega) h1, h2⟩,
          Box_subset_Box_lat (by omega) hd'⟩⟩
    |(torusGraph d M).fkEventProb freePartition p q
        (fun ω => A (resB (fun e => ω ((torusBoxEdgeEquiv hM).symm e).1))) -
     (regionGraph (Box d (r + S))).fkEventProb freePartition p q (fun ω => A (resB ω))| ≤
    ((inducedEdges (Box d r)).card : ℝ) * disc hd S p q :=
  torus_any_event_diff_free hd hS hM hp0 hp1 hq A (fun _e =>
    torus_edge_le_wired hd hM hp0 hp1 hq _)

/-- Symmetric arbitrary-event comparison for a finite region `Λ ⊇ B_{r+S}` against free `B_{r+S}`. -/
theorem fk_region_any_event_diff_free {d r S : ℕ} (hd : 0 < d) (hS : 1 ≤ S)
    {Λ : Finset (Site d)} (hsub : Box d (r + S) ⊆ Λ)
    (ξ : Setoid {x : Site d // x ∈ Λ})
    (hξ_avoid : ∀ u v : {x : Site d // x ∈ Λ}, ξ.r u v →
      u = v ∨ (u.1 ∉ Box d (r + S) ∧ v.1 ∉ Box d (r + S)) ∨
      (u.1 ∈ innerBoundary (Box d (r + S)) ∧ v.1 ∈ innerBoundary (Box d (r + S))) ∨
      (u.1 ∈ innerBoundary (Box d (r + S)) ∧ v.1 ∉ Box d (r + S)) ∨
      (u.1 ∉ Box d (r + S) ∧ v.1 ∈ innerBoundary (Box d (r + S))))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (A : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d r)} → Prop) :
    let resB (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d (r + S))}) :
        Config {e : LatticeEdge d // e ∈ inducedEdges (Box d r)} :=
      fun e => ω ⟨e.1, by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (by omega) h1, h2⟩,
          Box_subset_Box_lat (by omega) hd'⟩⟩
    let resΛ (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) :
        Config {e : LatticeEdge d // e ∈ inducedEdges (Box d (r + S))} :=
      fun e => ω ⟨e.1, by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd'⟩⟩
    |(regionGraph Λ).fkEventProb ξ p q (fun ω => A (resB (resΛ ω))) -
     (regionGraph (Box d (r + S))).fkEventProb freePartition p q (fun ω => A (resB ω))| ≤
    ((inducedEdges (Box d r)).card : ℝ) * disc hd S p q := by
  intro resB resΛ
  let E₀ : Finset {e : LatticeEdge d // e ∈ inducedEdges Λ} :=
    Finset.univ.filter fun e => e.1 ∈ inducedEdges (Box d (r + S))
  let eMap : {e : {e : LatticeEdge d // e ∈ inducedEdges Λ} // e ∈ E₀} ≃
      {e : LatticeEdge d // e ∈ inducedEdges (Box d (r + S))} :=
    { toFun := fun e => ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩
      invFun := fun e => ⟨⟨e.1, by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd'⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
      left_inv := fun _ => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun _ => by apply Subtype.ext; rfl }
  let S_H : Finset {e : LatticeEdge d // e ∈ inducedEdges (Box d (r + S))} :=
    Finset.univ.filter fun e => e.1 ∈ inducedEdges (Box d r)
  have h := fk_embed_any_event_diff_free (regionGraph Λ) ξ (regionGraph (Box d (r + S)))
    E₀ (fun x => ⟨x.1, hsub x.2⟩) (fun _ _ hx => Subtype.ext (congrArg (fun z => z.1) hx)) eMap
    (fun e => Or.inl ⟨Subtype.ext rfl, Subtype.ext rfl⟩)
    hp0 hp1 hq S_H (fun ω => A (resB ω))
    (fun ω₁ ω₂ hEq => by
      have : resB ω₁ = resB ω₂ := funext fun e =>
        hEq _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
      rw [this])
  refine h.trans ?_
  have hcard : S_H.card = (inducedEdges (Box d r)).card :=
    Finset.card_bij (fun e _ => e.1) (fun e he => (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ he => Subtype.ext he) (fun e he => ⟨⟨e, by
        rcases Finset.mem_filter.mp he with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (by omega) h1, h2⟩,
          Box_subset_Box_lat (by omega) hd'⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
  calc _ ≤ ∑ _e ∈ S_H, disc hd S p q := Finset.sum_le_sum fun e he => by
          obtain ⟨_, h2, h3⟩ := fk_box_edge_sandwich hd hS hsub ξ hξ_avoid hp0 hp1 hq e.1 (Finset.mem_filter.mp he).2
          have h2' : (regionGraph Λ).fkExpect ξ p q (fun ω => if ω (eMap.symm e).1 = true then 1 else 0) ≤
              (regionGraph (Box d (r + S))).fkExpect (wiredPartition (Box d (r + S))) p q
                (fun ω => if ω e = true then 1 else 0) := by
            exact h2
          have h3' : (regionGraph (Box d (r + S))).fkExpect (wiredPartition (Box d (r + S))) p q
                (fun ω => if ω e = true then 1 else 0) -
              (regionGraph (Box d (r + S))).fkExpect freePartition p q
                (fun ω => if ω e = true then 1 else 0) ≤ disc hd S p q := by
            exact h3
          linarith
    _ = (S_H.card : ℝ) * disc hd S p q := by simp
    _ = ((inducedEdges (Box d r)).card : ℝ) * disc hd S p q := by rw [hcard]

end FkSlab
