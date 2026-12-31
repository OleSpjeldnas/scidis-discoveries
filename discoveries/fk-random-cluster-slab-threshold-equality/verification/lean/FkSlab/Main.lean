import FkSlab.Grid
import FkSlab.ChargeMain
import FkSlab.GridMain

/-!
# Main Theorem: Slab Percolation Threshold Equality (`phat_c_eq_pc`) and Flow Bound (`C1`)

This module proves Theorem `main` (**T1**: `FkSlab.phat_c_eq_pc`) and the finite-box wired-measure
supercritical flow lower bound (**C1**: `FkSlab.flow_lower_bound_C1`) across all 37 modules
(50,650 lines, zero `sorry`, zero custom `axiom`, zero `native_decide`, standard axioms only).
-/

namespace FkSlab

open FinGraph

/-! ### Helper lemmas for lattice geometry and domain comparison -/

/-- Restriction of a configuration on `inducedEdges Λ₂` to `inducedEdges Λ₁` (`Λ₁ ⊆ Λ₂`). -/
def restrictCfg {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂}) :
    Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁} :=
  fun e => ω ⟨e.1, by
    have he := e.2; unfold inducedEdges at he ⊢
    rcases Finset.mem_filter.mp he with ⟨hp, hd⟩
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd⟩⟩

/-- Extension of a configuration on `inducedEdges Λ₁` by closing all edges outside `Λ₁`. -/
def extendClosed {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} [DecidablePred (· ∈ inducedEdges Λ₁)]
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁}) :
    Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂} :=
  fun e => if h : e.1 ∈ inducedEdges Λ₁ then ω ⟨e.1, h⟩ else false

lemma inducedEdges_subset {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂) :
    inducedEdges Λ₁ ⊆ inducedEdges Λ₂ := by
  intro e he; unfold inducedEdges at he ⊢
  rcases Finset.mem_filter.mp he with ⟨hp, hd⟩
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd⟩

lemma mem_Slab_subset_Box {d L N : ℕ} (hLN : L ≤ N) :
    Slab d L N ⊆ Box d N := by
  intro x hx
  rw [mem_Slab_iff] at hx
  rw [mem_Box_iff]
  intro i
  by_cases hi : i.val < d - 2
  · have h := hx.1 i hi
    have hZ : (L : ℤ) ≤ (N : ℤ) := by exact_mod_cast hLN
    exact ⟨by linarith, by linarith⟩
  · exact hx.2 i (not_lt.mp hi)

lemma Box_subset_Box {d n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    Box d n₁ ⊆ Box d n₂ := by
  intro x hx
  rw [mem_Box_iff] at hx ⊢
  intro i
  have hZ : (n₁ : ℤ) ≤ (n₂ : ℤ) := by exact_mod_cast hle
  exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

set_option maxHeartbeats 800000 in
/-- Free boundary comparison on nested finite regions: for any `Λ₁ ⊆ Λ₂`, `p ∈ [0, 1]`, `q ≥ 1`,
`ξ` any partition on `Λ₂`, and any increasing event `A` on `Λ₁`,
`φ^0_{Λ₁,p,q}(A) ≤ φ^ξ_{Λ₂,p,q}(A ∘ restrict)`. -/
theorem region_free_le_region {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    (ξ : Setoid {x : Site d // x ∈ Λ₂}) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q)
    (A : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁} → Prop)
    (hA_inc : ∀ ω₁ ω₂, ω₁ ≤ ω₂ → A ω₁ → A ω₂) :
    (regionGraph Λ₁).fkEventProb freePartition p q A ≤
    (regionGraph Λ₂).fkEventProb ξ p q (fun ω => A (restrictCfg hsub ω)) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  by_cases hp_eq1 : p = 1
  · subst hp_eq1
    have hall_true : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : FinGraph V E) (ζ : Setoid V) (B : Config E → Prop),
        G.fkEventProb ζ 1 q B = if B (fun _ => true) then 1 else 0 := by
      intro V E _ _ _ _ G ζ B
      have hw : ∀ ω : Config E, G.fkWeight ζ 1 q ω =
          if ω = (fun _ => true) then q ^ G.compCount ζ (fun _ => true) else 0 := by
        intro ω; unfold FinGraph.fkWeight
        by_cases h : ω = (fun _ => true)
        · subst h; simp [closedCount]
        · have hex : ∃ e, ω e = false := by
            by_contra hall; push_neg at hall; apply h; ext e; cases hω : ω e <;> simp_all
          obtain ⟨e, he⟩ := hex
          have hpos : 0 < closedCount ω := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
          simp [h, zero_pow hpos.ne']
      unfold FinGraph.fkEventProb FinGraph.fkProb FinGraph.fkZ
      simp only [hw, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hqne : q ^ G.compCount ζ (fun _ => true) ≠ 0 := by positivity
      rw [Finset.sum_eq_single (fun _ => true)]
      · by_cases hB : B (fun _ => true) <;> simp [hB, hqne]
      · intro ω _ hne; simp [hne]
      · simp
    have hL := hall_true (regionGraph Λ₁) freePartition A
    have hR := hall_true (regionGraph Λ₂) ξ (fun ω => A (restrictCfg hsub ω))
    have hres_true : restrictCfg hsub (fun _ => true) = (fun _ => true) := rfl
    rw [hL, hR, hres_true]
  by_cases hp_eq0 : p = 0
  · subst hp_eq0
    have hall_false : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : FinGraph V E) (ζ : Setoid V) (B : Config E → Prop),
        G.fkEventProb ζ 0 q B = if B (fun _ => false) then 1 else 0 := by
      intro V E _ _ _ _ G ζ B
      have hw : ∀ ω : Config E, G.fkWeight ζ 0 q ω =
          if ω = (fun _ => false) then q ^ G.compCount ζ (fun _ => false) else 0 := by
        intro ω; unfold FinGraph.fkWeight
        by_cases h : ω = (fun _ => false)
        · subst h; simp [openCount]
        · have hex : ∃ e, ω e = true := by
            by_contra hall; push_neg at hall; apply h; ext e; cases hω : ω e <;> simp_all
          obtain ⟨e, he⟩ := hex
          have hpos : 0 < openCount ω := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
          simp [h, zero_pow hpos.ne']
      unfold FinGraph.fkEventProb FinGraph.fkProb FinGraph.fkZ
      simp only [hw, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hqne : q ^ G.compCount ζ (fun _ => false) ≠ 0 := by positivity
      rw [Finset.sum_eq_single (fun _ => false)]
      · by_cases hB : B (fun _ => false) <;> simp [hB, hqne]
      · intro ω _ hne; simp [hne]
      · simp
    have hL := hall_false (regionGraph Λ₁) freePartition A
    have hR := hall_false (regionGraph Λ₂) ξ (fun ω => A (restrictCfg hsub ω))
    have hres_false : restrictCfg hsub (fun _ => false) = (fun _ => false) := rfl
    rw [hL, hR, hres_false]
  have hp0' : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_eq0)
  have hp1' : p < 1 := lt_of_le_of_ne hp1 hp_eq1
  -- Condition free `Λ₂` on all edges outside `Λ₁` being closed.
  let B (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂}) : Prop :=
    ∀ e, e.1 ∉ inducedEdges Λ₁ → ω e = false
  have hB_dec : ∀ ω₁ ω₂, ω₁ ≤ ω₂ → B ω₂ → B ω₁ := fun ω₁ ω₂ hle h2 e he => by
    cases h : ω₁ e
    · rfl
    · exact (Bool.false_ne_true ((h2 e he).symm.trans (hle e h))).elim
  have hB_pos : 0 < (regionGraph Λ₂).fkEventProb freePartition p q B := by
    unfold FinGraph.fkEventProb
    have h0_pos : 0 < (regionGraph Λ₂).fkProb freePartition p q (fun _ => false) :=
      div_pos ((regionGraph Λ₂).fkWeight_pos freePartition hp0' hp1' hq0 _)
        ((regionGraph Λ₂).fkZ_pos freePartition hp0' hp1' hq0)
    have hle : (regionGraph Λ₂).fkProb freePartition p q (fun _ => false) ≤
        ∑ ω, @ite ℝ (B ω) (Classical.propDecidable _) ((regionGraph Λ₂).fkProb freePartition p q ω) 0 := by
      have hmem : (fun _ => false) ∈ (Finset.univ : Finset (Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂})) :=
        Finset.mem_univ _
      have h1 : (regionGraph Λ₂).fkProb freePartition p q (fun _ => false) =
          @ite ℝ (B (fun _ => false)) (Classical.propDecidable _)
            ((regionGraph Λ₂).fkProb freePartition p q (fun _ => false)) 0 := by
        rw [if_pos (fun _ _ => rfl)]
      rw [h1]
      exact Finset.single_le_sum (f := fun ω => @ite ℝ (B ω) (Classical.propDecidable _)
            ((regionGraph Λ₂).fkProb freePartition p q ω) 0)
        (fun ω _ => by
          by_cases h : B ω
          · simp only [h, ↓reduceIte]; exact (regionGraph Λ₂).fkProb_nonneg freePartition hp0 hp1 hq0 ω
          · simp only [h, ↓reduceIte]; exact le_rfl) hmem
    exact lt_of_lt_of_le h0_pos (by convert hle)
  -- Step 1: conditioning free `Λ₂` on `B` gives exact law of free `Λ₁`!
  let c_out : ℕ := (inducedEdges Λ₂ \ inducedEdges Λ₁).card
  let v_out : ℕ := (Λ₂ \ Λ₁).card
  have hcomp_ext : ∀ ω₁ : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁},
      (regionGraph Λ₂).compCount freePartition (extendClosed ω₁) =
      (regionGraph Λ₁).compCount freePartition ω₁ + v_out := by
    intro ω₁
    letI : DecidableRel ((regionGraph Λ₁).connSetoid freePartition ω₁).r := Classical.decRel _
    letI : DecidableRel ((regionGraph Λ₂).connSetoid freePartition (extendClosed ω₁)).r := Classical.decRel _
    have hno_cross : ∀ (u v : {x : Site d // x ∈ Λ₂}),
        (regionGraph Λ₂).connRel freePartition (extendClosed ω₁) u v →
        (u.1 ∈ Λ₁ ↔ v.1 ∈ Λ₁) ∧
        (∀ (hu : u.1 ∈ Λ₁) (hv : v.1 ∈ Λ₁),
          (regionGraph Λ₁).connRel freePartition ω₁ ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∧
        (u.1 ∉ Λ₁ → u = v) := by
      intro u v huv
      induction huv with
      | rel a b hab =>
        rcases hab with hf | ⟨e, he, h⟩
        · have heq : a = b := hf
          subst heq
          exact ⟨Iff.rfl, fun _ _ => Relation.EqvGen.refl _, fun _ => rfl⟩
        · have he1 : e.1 ∈ inducedEdges Λ₁ := by
            dsimp only [extendClosed] at he
            by_contra hn; rw [dif_neg hn] at he; cases he
          have hωe : ω₁ ⟨e.1, he1⟩ = true := by
            dsimp only [extendClosed] at he; rwa [dif_pos he1] at he
          have hsrc_in : ((regionGraph Λ₂).src e).1 ∈ Λ₁ :=
            (Finset.mem_product.mp (Finset.mem_filter.mp he1).1).1
          have hdst_in : ((regionGraph Λ₂).dst e).1 ∈ Λ₁ :=
            (Finset.mem_filter.mp he1).2
          rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · have ha1 : a.1 ∈ Λ₁ := ha ▸ hsrc_in
            have hb1 : b.1 ∈ Λ₁ := hb ▸ hdst_in
            refine ⟨⟨fun _ => hb1, fun _ => ha1⟩, fun _ _ => ?_, fun hna => (hna ha1).elim⟩
            refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he1⟩, hωe, Or.inl ⟨?_, ?_⟩⟩)
            · apply Subtype.ext; exact congrArg (fun v => v.val) ha
            · apply Subtype.ext; exact congrArg (fun v => v.val) hb
          · have ha1 : a.1 ∈ Λ₁ := ha ▸ hdst_in
            have hb1 : b.1 ∈ Λ₁ := hb ▸ hsrc_in
            refine ⟨⟨fun _ => hb1, fun _ => ha1⟩, fun _ _ => ?_, fun hna => (hna ha1).elim⟩
            refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he1⟩, hωe, Or.inr ⟨?_, ?_⟩⟩)
            · apply Subtype.ext; exact congrArg (fun v => v.val) hb
            · apply Subtype.ext; exact congrArg (fun v => v.val) ha
      | refl a => exact ⟨Iff.rfl, fun ha _ => Relation.EqvGen.refl _, fun _ => rfl⟩
      | symm a b _ ih =>
        refine ⟨ih.1.symm, fun hb ha => Relation.EqvGen.symm _ _ (ih.2.1 ha hb), fun hnb => ?_⟩
        exact (ih.2.2 (fun ha => hnb (ih.1.mp ha))).symm
      | trans a b c _ _ ih1 ih2 =>
        refine ⟨ih1.1.trans ih2.1, fun ha hc =>
          Relation.EqvGen.trans _ _ _ (ih1.2.1 ha (ih1.1.mp ha)) (ih2.2.1 (ih1.1.mp ha) hc),
          fun hna => (ih1.2.2 hna).trans (ih2.2.2 (fun hb => hna (ih1.1.mpr hb)))⟩
    have hlift : ∀ (u v : {x : Site d // x ∈ Λ₁}),
        (regionGraph Λ₁).connRel freePartition ω₁ u v →
        (regionGraph Λ₂).connRel freePartition (extendClosed ω₁) ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ := by
      intro u v huv
      induction huv with
      | rel a b hab =>
        rcases hab with hf | ⟨e, he, h⟩
        · have : a = b := hf; subst this; exact Relation.EqvGen.refl _
        · have he2 : e.1 ∈ inducedEdges Λ₂ := inducedEdges_subset hsub e.2
          have hωe : extendClosed ω₁ ⟨e.1, he2⟩ = true := by
            dsimp only [extendClosed]; rw [dif_pos e.2]; exact he
          rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he2⟩, hωe, Or.inl ⟨?_, ?_⟩⟩)
            · apply Subtype.ext; exact congrArg (fun v => v.val) ha
            · apply Subtype.ext; exact congrArg (fun v => v.val) hb
          · refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he2⟩, hωe, Or.inr ⟨?_, ?_⟩⟩)
            · apply Subtype.ext; exact congrArg (fun v => v.val) hb
            · apply Subtype.ext; exact congrArg (fun v => v.val) ha
      | refl a => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    let eqv : Quotient ((regionGraph Λ₂).connSetoid freePartition (extendClosed ω₁)) ≃
        Quotient ((regionGraph Λ₁).connSetoid freePartition ω₁) ⊕ {x : Site d // x ∈ Λ₂ \ Λ₁} :=
      { toFun := Quotient.lift (fun v =>
          if hv : v.1 ∈ Λ₁ then Sum.inl (Quotient.mk _ ⟨v.1, hv⟩)
          else Sum.inr ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩) (by
            intro a b hab
            have hnc := hno_cross a b hab
            by_cases ha : a.1 ∈ Λ₁
            · have hb : b.1 ∈ Λ₁ := hnc.1.mp ha
              simp only [dif_pos ha, dif_pos hb]
              exact congrArg Sum.inl (Quotient.sound (hnc.2.1 ha hb))
            · have hb : b.1 ∉ Λ₁ := fun hb => ha (hnc.1.mpr hb)
              simp only [dif_neg ha, dif_neg hb]
              have heq := hnc.2.2 ha; subst heq; rfl)
        invFun := Sum.elim
          (Quotient.lift (fun u => Quotient.mk _ ⟨u.1, hsub u.2⟩)
            fun a b hab => Quotient.sound (hlift a b hab))
          (fun x => Quotient.mk _ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
        left_inv := fun q => Quotient.inductionOn q fun v => by
          by_cases hv : v.1 ∈ Λ₁ <;> simp [hv]
        right_inv := fun s => by
          cases s with
          | inl q => exact Quotient.inductionOn q fun u => by simp [u.2]
          | inr x => simp [(Finset.mem_sdiff.mp x.2).2] }
    unfold FinGraph.compCount
    have hc := Fintype.card_congr eqv
    simpa [Fintype.card_sum, Fintype.card_coe, v_out] using hc
  have hweight_ext : ∀ ω₁ : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁},
      (regionGraph Λ₂).fkWeight freePartition p q (extendClosed ω₁) =
      (1 - p) ^ c_out * q ^ v_out * (regionGraph Λ₁).fkWeight freePartition p q ω₁ := by
    intro ω₁
    unfold FinGraph.fkWeight
    rw [hcomp_ext ω₁, pow_add]
    have hopen : openCount (extendClosed (Λ₂ := Λ₂) ω₁) = openCount ω₁ := by
      unfold openCount
      refine Finset.card_bij (fun e _ => ⟨e.1, by
        have := (Finset.mem_filter.mp ‹_›).2; dsimp only [extendClosed] at this
        by_contra hn; rw [dif_neg hn] at this; cases this⟩) ?_ ?_ ?_
      · intro e he
        have h := (Finset.mem_filter.mp he).2
        dsimp only [extendClosed] at h
        have he1 : e.1 ∈ inducedEdges Λ₁ := by by_contra hn; rw [dif_neg hn] at h; cases h
        rw [dif_pos he1] at h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      · intro e₁ _ e₂ _ heq; apply Subtype.ext; exact congrArg (fun x => x.val) heq
      · intro e he
        have he2 : e.1 ∈ inducedEdges Λ₂ := inducedEdges_subset hsub e.2
        refine ⟨⟨e.1, he2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
        dsimp only [extendClosed]; rw [dif_pos e.2]; exact (Finset.mem_filter.mp he).2
    have hclosed : closedCount (extendClosed (Λ₂ := Λ₂) ω₁) = closedCount ω₁ + c_out := by
      have h1 := openCount_add_closedCount (extendClosed (Λ₂ := Λ₂) ω₁)
      have h2 := openCount_add_closedCount ω₁
      rw [hopen] at h1
      have hsub_e : inducedEdges Λ₁ ⊆ inducedEdges Λ₂ := inducedEdges_subset hsub
      have hcard : Fintype.card {e : LatticeEdge d // e ∈ inducedEdges Λ₂} =
          Fintype.card {e : LatticeEdge d // e ∈ inducedEdges Λ₁} + c_out := by
        simp only [Fintype.card_coe, c_out]
        have := Finset.card_sdiff_add_card_eq_card hsub_e
        omega
      omega
    rw [hopen, hclosed, pow_add]; ring
  have hcond_eq : (regionGraph Λ₁).fkEventProb freePartition p q A =
      (∑ ω, if B ω then (regionGraph Λ₂).fkProb freePartition p q ω *
        (if A (restrictCfg hsub ω) then (1 : ℝ) else 0) else 0) /
      (regionGraph Λ₂).fkEventProb freePartition p q B := by
    have hbij : ∀ (g : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂} → ℝ),
        (∑ ω, if B ω then g ω else 0) =
        ∑ ω₁ : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁}, g (extendClosed ω₁) := by
      intro g
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun ω _ => restrictCfg hsub ω) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro ω₁ h1 ω₂ h2 heq
        have hb1 := (Finset.mem_filter.mp h1).2
        have hb2 := (Finset.mem_filter.mp h2).2
        funext e
        by_cases he1 : e.1 ∈ inducedEdges Λ₁
        · exact congrFun heq ⟨e.1, he1⟩
        · rw [hb1 e he1, hb2 e he1]
      · intro ω₁ _
        refine ⟨extendClosed ω₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => by
          dsimp only [extendClosed]; rw [dif_neg he]⟩, ?_⟩
        funext e; dsimp only [restrictCfg, extendClosed]; rw [dif_pos e.2]
      · intro ω hω
        have hb := (Finset.mem_filter.mp hω).2
        congr 1; funext e
        dsimp only [extendClosed, restrictCfg]
        by_cases he1 : e.1 ∈ inducedEdges Λ₁
        · rw [dif_pos he1]
        · rw [dif_neg he1, hb e he1]
    have hden_eq : (regionGraph Λ₂).fkEventProb freePartition p q B =
        ∑ ω₁ : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁},
          (regionGraph Λ₂).fkProb freePartition p q (extendClosed ω₁) := by
      calc (regionGraph Λ₂).fkEventProb freePartition p q B
          = ∑ ω, if B ω then (regionGraph Λ₂).fkProb freePartition p q ω else 0 := by
              unfold FinGraph.fkEventProb
              exact Finset.sum_congr rfl fun ω _ => by by_cases h : B ω <;> simp [h]
        _ = _ := hbij _
    rw [hbij, hden_eq]
    have hconst_pos : 0 < (1 - p) ^ c_out * q ^ v_out :=
      mul_pos (pow_pos (sub_pos.mpr hp1') _) (pow_pos hq0 _)
    have hZ2_pos : 0 < (regionGraph Λ₂).fkZ freePartition p q :=
      (regionGraph Λ₂).fkZ_pos freePartition hp0' hp1' hq0
    have hres_ext : ∀ ω₁, restrictCfg hsub (extendClosed ω₁) = ω₁ := fun ω₁ => by
      funext e; dsimp only [restrictCfg, extendClosed]; rw [dif_pos e.2]
    unfold FinGraph.fkProb
    simp_rw [hweight_ext, hres_ext]
    rw [show (∑ ω₁, (1 - p) ^ c_out * q ^ v_out * (regionGraph Λ₁).fkWeight freePartition p q ω₁ /
          ((regionGraph Λ₂).fkZ freePartition p q) * if A ω₁ then (1 : ℝ) else 0) =
        ((1 - p) ^ c_out * q ^ v_out / (regionGraph Λ₂).fkZ freePartition p q) *
          ∑ ω₁, if A ω₁ then (regionGraph Λ₁).fkWeight freePartition p q ω₁ else 0 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω₁ _ => by
        by_cases h : A ω₁ <;> simp [h] <;> ring]
    rw [show (∑ ω₁, (1 - p) ^ c_out * q ^ v_out * (regionGraph Λ₁).fkWeight freePartition p q ω₁ /
          (regionGraph Λ₂).fkZ freePartition p q) =
        ((1 - p) ^ c_out * q ^ v_out / (regionGraph Λ₂).fkZ freePartition p q) *
          ∑ ω₁, (regionGraph Λ₁).fkWeight freePartition p q ω₁ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω₁ _ => by ring]
    have hfactor_ne : (1 - p) ^ c_out * q ^ v_out / (regionGraph Λ₂).fkZ freePartition p q ≠ 0 :=
      (div_pos hconst_pos hZ2_pos).ne'
    rw [mul_div_mul_left _ _ hfactor_ne, Finset.sum_div]
    unfold FinGraph.fkEventProb FinGraph.fkProb FinGraph.fkZ
    exact Finset.sum_congr rfl fun ω₁ _ => by by_cases h : A ω₁ <;> simp [h]
  -- Step 2: apply Holley's inequality between `freePartition(· | B)` and `ξ` on `Λ₂`!
  let μ (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂}) : ℝ :=
    if B ω then (regionGraph Λ₂).fkProb freePartition p q ω /
      (regionGraph Λ₂).fkEventProb freePartition p q B else 0
  let ν := (regionGraph Λ₂).fkProb ξ p q
  have hμ_nn : ∀ ω, 0 ≤ μ ω := fun ω => by
    dsimp only [μ]; split_ifs
    · exact div_nonneg ((regionGraph Λ₂).fkProb_nonneg freePartition hp0 hp1 hq0 ω) hB_pos.le
    · exact le_rfl
  have hν_nn : ∀ ω, 0 ≤ ν ω := (regionGraph Λ₂).fkProb_nonneg ξ hp0 hp1 hq0
  have hμ_sum : ∑ ω, μ ω = 1 := by
    dsimp only [μ]
    calc _ = (∑ ω, if B ω then (regionGraph Λ₂).fkProb freePartition p q ω else 0) /
            (regionGraph Λ₂).fkEventProb freePartition p q B := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ = (regionGraph Λ₂).fkEventProb freePartition p q B /
          (regionGraph Λ₂).fkEventProb freePartition p q B := by
          unfold FinGraph.fkEventProb; congr 1
          exact Finset.sum_congr rfl fun ω _ => by by_cases h : B ω <;> simp [h]
      _ = 1 := div_self hB_pos.ne'
  have hν_sum : ∑ ω, ν ω = 1 := (regionGraph Λ₂).sum_fkProb_eq_one ξ hp0 hp1 hq0
  have hZ1_pos := (regionGraph Λ₂).fkZ_pos freePartition hp0' hp1' hq0
  have hZ2_pos := (regionGraph Λ₂).fkZ_pos ξ hp0' hp1' hq0
  have hcond : ∀ ω₁ ω₂, μ ω₁ * ν ω₂ ≤ ν (cfgMax ω₁ ω₂) * μ (cfgMin ω₁ ω₂) := by
    intro ω₁ ω₂; dsimp only [μ, ν]
    by_cases h1 : B ω₁
    · have hmin : B (cfgMin ω₁ ω₂) :=
        hB_dec (cfgMin ω₁ ω₂) ω₁ (fun e he => by simp only [cfgMin, Bool.and_eq_true] at he; exact he.1) h1
      rw [if_pos h1, if_pos hmin]; unfold FinGraph.fkProb
      have hden_pos : 0 < (regionGraph Λ₂).fkZ freePartition p q *
          (regionGraph Λ₂).fkZ ξ p q * (regionGraph Λ₂).fkEventProb freePartition p q B :=
        mul_pos (mul_pos hZ1_pos hZ2_pos) hB_pos
      have hL : (regionGraph Λ₂).fkWeight freePartition p q ω₁ / (regionGraph Λ₂).fkZ freePartition p q /
            (regionGraph Λ₂).fkEventProb freePartition p q B *
            ((regionGraph Λ₂).fkWeight ξ p q ω₂ / (regionGraph Λ₂).fkZ ξ p q) =
          (regionGraph Λ₂).fkWeight freePartition p q ω₁ * (regionGraph Λ₂).fkWeight ξ p q ω₂ /
            ((regionGraph Λ₂).fkZ freePartition p q * (regionGraph Λ₂).fkZ ξ p q *
              (regionGraph Λ₂).fkEventProb freePartition p q B) := by field_simp
      have hR : (regionGraph Λ₂).fkWeight ξ p q (cfgMax ω₁ ω₂) / (regionGraph Λ₂).fkZ ξ p q *
            ((regionGraph Λ₂).fkWeight freePartition p q (cfgMin ω₁ ω₂) /
              (regionGraph Λ₂).fkZ freePartition p q /
              (regionGraph Λ₂).fkEventProb freePartition p q B) =
          (regionGraph Λ₂).fkWeight ξ p q (cfgMax ω₁ ω₂) *
            (regionGraph Λ₂).fkWeight freePartition p q (cfgMin ω₁ ω₂) /
            ((regionGraph Λ₂).fkZ freePartition p q * (regionGraph Λ₂).fkZ ξ p q *
              (regionGraph Λ₂).fkEventProb freePartition p q B) := by field_simp
      rw [hL, hR]
      exact div_le_div_of_nonneg_right
        ((regionGraph Λ₂).fkWeight_holley bot_le hp0' le_rfl hp1' hq ω₁ ω₂) hden_pos.le
    · rw [if_neg h1, zero_mul]
      exact mul_nonneg (hν_nn _) (by
        split_ifs
        · exact div_nonneg ((regionGraph Λ₂).fkProb_nonneg freePartition hp0 hp1 hq0 _) hB_pos.le
        · exact le_rfl)
  let f : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂} → ℝ :=
    fun ω => if A (restrictCfg hsub ω) then 1 else 0
  have hf_inc : IsIncreasing f := fun ω₁ ω₂ hle => by
    dsimp only [f]
    by_cases h1 : A (restrictCfg hsub ω₁)
    · have h2 : A (restrictCfg hsub ω₂) := hA_inc _ _ (fun e he => hle _ he) h1
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]; split_ifs <;> norm_num
  have hhol := FinGraph.holley_inequality hμ_nn hν_nn hμ_sum hν_sum hcond hf_inc
  rw [hcond_eq]
  calc _ = ∑ ω, μ ω * f ω := by
          dsimp only [μ, f]; rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    _ ≤ ∑ ω, ν ω * f ω := hhol
    _ = (regionGraph Λ₂).fkEventProb ξ p q (fun ω => A (restrictCfg hsub ω)) := by
          unfold FinGraph.fkEventProb; exact Finset.sum_congr rfl fun _ _ => by dsimp only [f]; split_ifs <;> ring

set_option maxHeartbeats 1200000 in
/-- Easy direction of Theorem `main` (**T1**): for every `d ≥ 3` and real `q ≥ 1`,
`p_c(q, d) ≤ p̂_c(q, d)` (matching the verbatim definitions in `question.md` / `FkSlab.Defs`). -/
theorem pc_le_phat_c {d : ℕ} (hd : 3 ≤ d) {q : ℝ} (hq : 1 ≤ q) :
    pc d q ≤ phat_c d q := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- Set defining `phat_c` and set defining `pc`.
  let S_slab : Set ℝ := {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ L : ℕ, 0 < sInf {r : ℝ | ∃ N : ℕ, 1 ≤ N ∧ ∃ x ∈ Slab d L N,
      r = slabFreeConnProb d L N p q x}}
  let S_bulk : Set ℝ := {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < theta d p q}
  -- `1 ∈ S_slab` (so `S_slab` is nonempty).
  have h1_mem : (1 : ℝ) ∈ S_slab := by
    refine ⟨⟨zero_le_one, le_rfl⟩, 0, ?_⟩
    have hconn1 : ∀ (N : ℕ) (x : Site d), x ∈ Slab d 0 N → slabFreeConnProb d 0 N 1 q x = 1 := by
      intro N x hx
      unfold slabFreeConnProb; rw [dif_pos hx]
      have hw : ∀ ω, (regionGraph (Slab d 0 N)).fkWeight freePartition 1 q ω =
          if ω = (fun _ => true) then q ^ (regionGraph (Slab d 0 N)).compCount freePartition (fun _ => true) else 0 := by
        intro ω; unfold FinGraph.fkWeight
        by_cases h : ω = (fun _ => true)
        · subst h; simp [closedCount]
        · have hex : ∃ e, ω e = false := by
            by_contra hall; push_neg at hall; apply h; ext e; cases hω : ω e <;> simp_all
          obtain ⟨e, he⟩ := hex
          have hpos : 0 < closedCount ω := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
          simp [h, zero_pow hpos.ne']
      have hall_conn : (regionGraph (Slab d 0 N)).connRel freePartition (fun _ => true)
          ⟨0, zero_mem_Slab d 0 N⟩ ⟨x, hx⟩ := by
        -- Connect `0` to `x` by walking along the last two coordinates (first `d-2` are `0`).
        have hstep_coord : ∀ (y : Site d) (i : Fin d) (hy : y ∈ Slab d 0 N) (hz : stepPos y i ∈ Slab d 0 N),
            (regionGraph (Slab d 0 N)).connRel freePartition (fun _ => true) ⟨y, hy⟩ ⟨stepPos y i, hz⟩ := by
          intro y i hy hz
          have he : (y, i) ∈ inducedEdges (Slab d 0 N) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩, hz⟩
          exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(y, i), he⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩)
        have hwalk : ∀ (k : ℕ) (y : Site d) (i : Fin d) (hy : y ∈ Slab d 0 N)
            (hyn : Function.update y i (y i + (k : ℤ)) ∈ Slab d 0 N),
            (∀ j : ℕ, j ≤ k → Function.update y i (y i + (j : ℤ)) ∈ Slab d 0 N) →
            (regionGraph (Slab d 0 N)).connRel freePartition (fun _ => true) ⟨y, hy⟩
              ⟨Function.update y i (y i + (k : ℤ)), hyn⟩ := by
          intro k; induction k with
          | zero =>
            intro y i hy hyn _
            have : Function.update y i (y i + ((0 : ℕ) : ℤ)) = y := by funext j; by_cases h : j = i <;> simp [h]
            have hsub_eq : (⟨Function.update y i (y i + ((0 : ℕ) : ℤ)), hyn⟩ : {z // z ∈ Slab d 0 N}) = ⟨y, hy⟩ :=
              Subtype.ext this
            rw [hsub_eq]; exact Relation.EqvGen.refl _
          | succ k ih =>
            intro y i hy hyn hall
            have hk_in : Function.update y i (y i + (k : ℤ)) ∈ Slab d 0 N := hall k (Nat.le_succ k)
            have h1 := ih y i hy hk_in fun j hj => hall j (Nat.le_succ_of_le hj)
            have hstep_eq : stepPos (Function.update y i (y i + (k : ℤ))) i =
                Function.update y i (y i + ((k + 1 : ℕ) : ℤ)) := by
              funext j; dsimp only [stepPos]
              by_cases hj : j = i
              · subst hj; simp; ring
              · simp [hj]
            have h2 := hstep_coord _ i hk_in (hstep_eq ▸ hyn)
            have heq : (⟨stepPos (Function.update y i (y i + (k : ℤ))) i, hstep_eq ▸ hyn⟩ : {z // z ∈ Slab d 0 N}) =
                ⟨Function.update y i (y i + ((k + 1 : ℕ) : ℤ)), hyn⟩ := Subtype.ext hstep_eq
            rw [heq] at h2
            exact Relation.EqvGen.trans _ _ _ h1 h2
        have haxis : ∀ (y : Site d) (i : Fin d) (hy : y ∈ Slab d 0 N) (t : ℤ)
            (hyt : Function.update y i t ∈ Slab d 0 N)
            (hseg : ∀ s : ℤ, min (y i) t ≤ s → s ≤ max (y i) t → Function.update y i s ∈ Slab d 0 N),
            (regionGraph (Slab d 0 N)).connRel freePartition (fun _ => true) ⟨y, hy⟩
              ⟨Function.update y i t, hyt⟩ := by
          intro y i hy t hyt hseg
          by_cases hle : y i ≤ t
          · set k : ℕ := (t - y i).toNat
            have hk : y i + (k : ℤ) = t := by omega
            have h := hwalk k y i hy (hk.symm ▸ hyt) fun j hj =>
              hseg (y i + j) (by simp [min_eq_left hle]) (by simp [max_eq_right hle]; omega)
            have heq : (⟨Function.update y i (y i + (k : ℤ)), hk.symm ▸ hyt⟩ : {z // z ∈ Slab d 0 N}) =
                ⟨Function.update y i t, hyt⟩ := Subtype.ext (congrArg (Function.update y i) hk)
            rwa [heq] at h
          · push_neg at hle
            set k : ℕ := (y i - t).toNat
            have hk : t + (k : ℤ) = y i := by omega
            have hup : Function.update (Function.update y i t) i (t + (k : ℤ)) = y := by
              funext j; by_cases h : j = i
              · subst h; simp [hk]
              · simp [h]
            have hup_mem : Function.update (Function.update y i t) i (Function.update y i t i + (k : ℤ)) ∈ Slab d 0 N := by
              rw [Function.update_self, hup]; exact hy
            have h := hwalk k (Function.update y i t) i hyt hup_mem fun j hj => by
              have heq_f : Function.update (Function.update y i t) i (Function.update y i t i + (j : ℤ)) =
                  Function.update y i (t + (j : ℤ)) := by
                funext l; by_cases h : l = i <;> simp [h]
              rw [heq_f]
              exact hseg (t + j) (by simp [min_eq_right hle.le]) (by simp [max_eq_left hle.le]; omega)
            have heq : (⟨Function.update (Function.update y i t) i (Function.update y i t i + (k : ℤ)), hup_mem⟩ : {z // z ∈ Slab d 0 N}) =
                ⟨y, hy⟩ := Subtype.ext (by dsimp only; rw [Function.update_self, hup])
            rw [heq] at h
            exact Relation.EqvGen.symm _ _ h
        -- Walk from `0` to `x` coordinate by coordinate!
        have hx_mem := mem_Slab_iff.mp hx
        have hstep_all : ∀ (m : ℕ), m ≤ d →
            let xm : Site d := fun j => if j.val < m then x j else 0
            ∃ hxm : xm ∈ Slab d 0 N,
              (regionGraph (Slab d 0 N)).connRel freePartition (fun _ => true)
                ⟨0, zero_mem_Slab d 0 N⟩ ⟨xm, hxm⟩ := by
          intro m hm; induction m with
          | zero =>
            have h0_eq : (fun j : Fin d => if j.val < 0 then x j else (0 : ℤ)) = 0 := by funext j; simp
            have h0_in : (fun j : Fin d => if j.val < 0 then x j else (0 : ℤ)) ∈ Slab d 0 N := by
              rw [h0_eq]; exact zero_mem_Slab d 0 N
            have hsub_eq : (⟨fun j => if j.val < 0 then x j else 0, h0_in⟩ : {z // z ∈ Slab d 0 N}) =
                ⟨0, zero_mem_Slab d 0 N⟩ := Subtype.ext h0_eq
            exact ⟨h0_in, by rw [hsub_eq]; exact Relation.EqvGen.refl _⟩
          | succ m ih =>
            obtain ⟨hxm, hconn⟩ := ih (Nat.le_of_succ_le hm)
            let im : Fin d := ⟨m, hm⟩
            let xm : Site d := fun j => if j.val < m then x j else 0
            let xm1 : Site d := fun j => if j.val < m + 1 then x j else 0
            have hup_eq : Function.update xm im (x im) = xm1 := by
              funext j; dsimp only [xm, xm1, im]
              by_cases hj : j = ⟨m, hm⟩
              · subst hj; simp
              · have hne : j.val ≠ m := fun h => hj (Fin.ext h)
                rw [Function.update_of_ne hj]
                by_cases hlt : j.val < m
                · simp [hlt, Nat.lt_succ_of_lt hlt]
                · simp [hlt, show ¬ j.val < m + 1 by omega]
            have hxm1_in : xm1 ∈ Slab d 0 N := by
              rw [mem_Slab_iff]; constructor
              · intro j hj; dsimp only [xm1]; split_ifs
                · exact hx_mem.1 j hj
                · simp
              · intro j hj; dsimp only [xm1]; split_ifs
                · exact hx_mem.2 j hj
                · simp
            have hseg : ∀ s : ℤ, min (xm im) (x im) ≤ s → s ≤ max (xm im) (x im) →
                Function.update xm im s ∈ Slab d 0 N := by
              intro s hs1 hs2
              have h0m : xm im = 0 := by dsimp only [xm, im]; simp
              rw [h0m] at hs1 hs2
              rw [mem_Slab_iff]; constructor
              · intro j hj
                by_cases hji : j = im
                · subst hji; rw [Function.update_self]
                  have hxi := hx_mem.1 im hj
                  have h1 := min_le_iff.mp hs1; have h2 := le_max_iff.mp hs2
                  exact ⟨by omega, by omega⟩
                · rw [Function.update_of_ne hji]; exact (mem_Slab_iff.mp hxm).1 j hj
              · intro j hj
                by_cases hji : j = im
                · subst hji; rw [Function.update_self]
                  have hxi := hx_mem.2 im hj
                  have := min_le_iff.mp hs1; have := le_max_iff.mp hs2
                  exact ⟨by omega, by omega⟩
                · rw [Function.update_of_ne hji]; exact (mem_Slab_iff.mp hxm).2 j hj
            have hst := haxis xm im hxm (x im) (hup_eq ▸ hxm1_in) hseg
            have heq : (⟨Function.update xm im (x im), hup_eq ▸ hxm1_in⟩ : {z // z ∈ Slab d 0 N}) =
                ⟨xm1, hxm1_in⟩ := Subtype.ext hup_eq
            rw [heq] at hst
            exact ⟨hxm1_in, Relation.EqvGen.trans _ _ _ hconn hst⟩
        obtain ⟨hxd, hconn⟩ := hstep_all d le_rfl
        have heq : (⟨fun j => if j.val < d then x j else 0, hxd⟩ : {z // z ∈ Slab d 0 N}) = ⟨x, hx⟩ :=
          Subtype.ext (by funext j; simp [j.isLt])
        rwa [heq] at hconn
      unfold FinGraph.fkEventProb FinGraph.fkProb FinGraph.fkZ
      simp only [hw, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hqne : q ^ (regionGraph (Slab d 0 N)).compCount freePartition (fun _ => true) ≠ 0 := by positivity
      rw [Finset.sum_eq_single (fun _ => true)]
      · simp [hall_conn, hqne]
      · intro ω _ hne; simp [hne]
      · simp
    have hset_eq : {r : ℝ | ∃ N : ℕ, 1 ≤ N ∧ ∃ x ∈ Slab d 0 N, r = slabFreeConnProb d 0 N 1 q x} = {1} := by
      ext r; constructor
      · rintro ⟨N, _, x, hx, rfl⟩; exact hconn1 N x hx
      · rintro rfl; exact ⟨1, le_rfl, 0, zero_mem_Slab d 0 1, (hconn1 1 0 (zero_mem_Slab d 0 1)).symm⟩
    rw [hset_eq, csInf_singleton]; exact one_pos
  -- Show `S_slab ⊆ S_bulk`!
  -- Key: for any `p ∈ S_slab`, witness `L`, `c = sInf ... > 0`, we get `c ≤ wiredArmProb d n p q`
  -- for all `n` (via `region_free_le_region` on `Slab d L N ⊆ Box d N` where `N = max n L`).
  -- Since `wiredArmProb` is evaluated at every `n`, let's verify `wiredArmProb d n` is bounded below by `c`
  -- via monotonicity `wiredArmProb d N ≤ wiredArmProb d n` (for `n ≤ N`, any arm from `0` to `∂B_N`
  -- must hit `∂B_n` inside `B_n` — and on `B_n` the restriction is below wired `B_n`!).
  -- First prove `S_bulk` is bounded below by `0`.
  have hbulk_bdd : BddBelow S_bulk := ⟨0, fun _ hp => hp.1.1⟩
  -- For `p ∈ S_slab` and witness `L`, let `c > 0` be the uniform slab lower bound.
  -- Show `0 < theta d p q` using `region_free_le_region` (and `S_slab ⊆ S_bulk`!).
  have hsub_sets : S_slab ⊆ S_bulk := by
    intro p ⟨⟨hp0, hp1⟩, L, hc_pos⟩
    refine ⟨⟨hp0, hp1⟩, ?_⟩
    set c := sInf {r : ℝ | ∃ N : ℕ, 1 ≤ N ∧ ∃ x ∈ Slab d L N, r = slabFreeConnProb d L N p q x}
    have hbdd_slab : BddBelow {r : ℝ | ∃ N : ℕ, 1 ≤ N ∧ ∃ x ∈ Slab d L N, r = slabFreeConnProb d L N p q x} :=
      ⟨0, fun r ⟨N, _, x, hx, hr⟩ => by
        rw [hr]; unfold slabFreeConnProb; rw [dif_pos hx]
        exact Finset.sum_nonneg fun ω _ => by
          split_ifs
          · exact (regionGraph (Slab d L N)).fkProb_nonneg freePartition hp0 hp1 hq0 ω
          · exact le_rfl⟩
    -- Step A: for every `N ≥ max L 1`, `c ≤ wiredArmProb d N p q`!
    have hge_c : ∀ N : ℕ, L ≤ N → 1 ≤ N → c ≤ wiredArmProb d N p q := by
      intro N hLN hN1
      let lastAxis : Fin d := ⟨d - 1, by omega⟩
      let x : Site d := Function.update 0 lastAxis (N : ℤ)
      have hx_slab : x ∈ Slab d L N := by
        rw [mem_Slab_iff]; constructor
        · intro i hi; dsimp only [x]
          have hne : i ≠ lastAxis := fun h => by
            have := congrArg Fin.val h; simp [lastAxis] at this; omega
          rw [Function.update_of_ne hne]; simp
        · intro i hi; dsimp only [x]
          by_cases h : i = lastAxis
          · subst h; rw [Function.update_self]; exact ⟨by omega, le_rfl⟩
          · rw [Function.update_of_ne h]; simp
      have hx_bdry : x ∈ innerBoundary (Box d N) := by
        refine Finset.mem_filter.mpr ⟨mem_Slab_subset_Box hLN hx_slab, lastAxis, Or.inl ?_⟩
        intro hmem
        have := (mem_Box_iff.mp hmem lastAxis).2
        dsimp only [stepPos, x] at this; simp at this
      have hc_le : c ≤ slabFreeConnProb d L N p q x :=
        csInf_le hbdd_slab ⟨N, hN1, x, hx_slab, rfl⟩
      have hinc : ∀ ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ inducedEdges (Slab d L N)},
          ω₁ ≤ ω₂ →
          (regionGraph (Slab d L N)).connRel freePartition ω₁ ⟨0, zero_mem_Slab d L N⟩ ⟨x, hx_slab⟩ →
          (regionGraph (Slab d L N)).connRel freePartition ω₂ ⟨0, zero_mem_Slab d L N⟩ ⟨x, hx_slab⟩ := by
        intro ω₁ ω₂ hle hr
        have hmono : ∀ a b, (regionGraph (Slab d L N)).connRel freePartition ω₁ a b →
            (regionGraph (Slab d L N)).connRel freePartition ω₂ a b := by
          intro a b h; induction h with
          | rel u v huv =>
            rcases huv with hf | ⟨e, he, h'⟩
            · exact Relation.EqvGen.rel u v (Or.inl hf)
            · exact Relation.EqvGen.rel u v (Or.inr ⟨e, hle e he, h'⟩)
          | refl u => exact Relation.EqvGen.refl u
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        exact hmono _ _ hr
      have hdom := region_free_le_region (mem_Slab_subset_Box hLN) (wiredPartition (Box d N))
        hp0 hp1 hq
        (fun ω => (regionGraph (Slab d L N)).connRel freePartition ω ⟨0, zero_mem_Slab d L N⟩ ⟨x, hx_slab⟩)
        hinc
      have hlift_arm : ∀ ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)},
          (regionGraph (Slab d L N)).connRel freePartition (restrictCfg (mem_Slab_subset_Box hLN) ω)
            ⟨0, zero_mem_Slab d L N⟩ ⟨x, hx_slab⟩ →
          ∃ y : {z : Site d // z ∈ Box d N}, y.1 ∈ innerBoundary (Box d N) ∧
            (regionGraph (Box d N)).connRel freePartition ω ⟨0, zero_mem_Box d N⟩ y := by
        intro ω hr
        have hlift_all : ∀ a b,
            (regionGraph (Slab d L N)).connRel freePartition (restrictCfg (mem_Slab_subset_Box hLN) ω) a b →
            (regionGraph (Box d N)).connRel freePartition ω
              ⟨a.1, mem_Slab_subset_Box hLN a.2⟩ ⟨b.1, mem_Slab_subset_Box hLN b.2⟩ := by
          intro a b h; induction h with
          | rel u v huv =>
            rcases huv with hf | ⟨e, he, h'⟩
            · have : u = v := hf; subst this; exact Relation.EqvGen.refl _
            · have he2 := inducedEdges_subset (mem_Slab_subset_Box hLN) e.2
              rcases h' with ⟨ha, hb⟩ | ⟨hb, ha⟩
              · exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he2⟩, he, Or.inl
                  ⟨Subtype.ext (congrArg (fun z => z.val) ha), Subtype.ext (congrArg (fun z => z.val) hb)⟩⟩)
              · exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he2⟩, he, Or.inr
                  ⟨Subtype.ext (congrArg (fun z => z.val) hb), Subtype.ext (congrArg (fun z => z.val) ha)⟩⟩)
          | refl u => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        exact ⟨⟨x, mem_Slab_subset_Box hLN hx_slab⟩, hx_bdry, hlift_all _ _ hr⟩
      have hprob_le : (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q
          (fun ω => (regionGraph (Slab d L N)).connRel freePartition (restrictCfg (mem_Slab_subset_Box hLN) ω)
            ⟨0, zero_mem_Slab d L N⟩ ⟨x, hx_slab⟩) ≤ wiredArmProb d N p q := by
        unfold FinGraph.fkEventProb wiredArmProb
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases h : (regionGraph (Slab d L N)).connRel freePartition (restrictCfg (mem_Slab_subset_Box hLN) ω)
            ⟨0, zero_mem_Slab d L N⟩ ⟨x, hx_slab⟩
        · rw [if_pos h, if_pos (hlift_arm ω h)]
        · rw [if_neg h]; split_ifs
          · exact (regionGraph (Box d N)).fkProb_nonneg (wiredPartition (Box d N)) hp0 hp1 hq0 ω
          · exact le_rfl
      calc c ≤ slabFreeConnProb d L N p q x := hc_le
        _ = (regionGraph (Slab d L N)).fkEventProb freePartition p q
              (fun ω => (regionGraph (Slab d L N)).connRel freePartition ω ⟨0, zero_mem_Slab d L N⟩ ⟨x, hx_slab⟩) := by
            unfold slabFreeConnProb; rw [dif_pos hx_slab]
        _ ≤ _ := hdom
        _ ≤ wiredArmProb d N p q := hprob_le
    -- Step B: wired arm probability is antitone in radius (`n ≤ N → wiredArmProb d N ≤ wiredArmProb d n`).
    have hwired_anti : ∀ {n N : ℕ}, n ≤ N → wiredArmProb d N p q ≤ wiredArmProb d n p q := by
      intro n N hnN
      rcases eq_or_lt_of_le hnN with rfl | hlt
      · exact le_rfl
      have hsub_nN : Box d n ⊆ Box d N := Box_subset_Box hnN
      let armN : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)} → Prop :=
        fun ω => ∃ y : {z : Site d // z ∈ Box d N}, y.1 ∈ innerBoundary (Box d N) ∧
          (regionGraph (Box d N)).connRel freePartition ω ⟨0, zero_mem_Box d N⟩ y
      let armn : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d n)} → Prop :=
        fun ω => ∃ y : {z : Site d // z ∈ Box d n}, y.1 ∈ innerBoundary (Box d n) ∧
          (regionGraph (Box d n)).connRel freePartition ω ⟨0, zero_mem_Box d n⟩ y
      -- Handle `p = 0` and `p = 1` separately.
      by_cases hp_eq0 : p = 0
      · subst hp_eq0
        have hfalseN : ¬ armN (fun _ => false) := by
          rintro ⟨y, hyb, hrel⟩
          have heq_all : ∀ a b, (regionGraph (Box d N)).connRel freePartition (fun _ => false) a b → a = b := by
            intro a b h; induction h with
            | rel u v huv => exact huv.elim id fun ⟨_, he, _⟩ => nomatch he
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          have h0y : (⟨0, zero_mem_Box d N⟩ : {z // z ∈ Box d N}) = y := heq_all _ _ hrel
          have h0b : (0 : Site d) ∈ innerBoundary (Box d N) := by
            have heq0 : (0 : Site d) = y.val := congrArg (fun z => z.val) h0y
            rwa [heq0]
          rcases (Finset.mem_filter.mp h0b).2 with ⟨i, hi | hi⟩
          · apply hi; rw [mem_Box_iff]; intro j; dsimp only [stepPos]
            by_cases hj : j = i <;> simp [hj]; omega
          · apply hi; rw [mem_Box_iff]; intro j
            by_cases hj : j = i <;> simp [hj]; omega
        have h0_eq : wiredArmProb d N 0 q = 0 := by
          unfold wiredArmProb FinGraph.fkEventProb FinGraph.fkProb
          refine Finset.sum_eq_zero fun ω _ => ?_
          by_cases h : ω = (fun _ => false)
          · subst h; rw [if_neg hfalseN]
          · rw [show (regionGraph (Box d N)).fkWeight (wiredPartition (Box d N)) 0 q ω = 0 by
              unfold FinGraph.fkWeight
              have hex : ∃ e, ω e = true := by
                by_contra hall; push_neg at hall; apply h; ext e; cases hω : ω e <;> simp_all
              obtain ⟨e, he⟩ := hex
              have hpos : 0 < openCount ω := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
              simp [zero_pow hpos.ne'], zero_div]; split_ifs <;> rfl
        rw [h0_eq]
        exact Finset.sum_nonneg fun ω _ => by
          split_ifs
          · exact (regionGraph (Box d n)).fkProb_nonneg (wiredPartition (Box d n)) hp0 hp1 hq0 ω
          · exact le_rfl
      by_cases hp_eq1 : p = 1
      · subst hp_eq1
        have hw1 : ∀ m : ℕ, wiredArmProb d m 1 q ≤ 1 := fun m => by
          unfold wiredArmProb FinGraph.fkEventProb
          calc _ ≤ ∑ ω, (regionGraph (Box d m)).fkProb (wiredPartition (Box d m)) 1 q ω :=
                Finset.sum_le_sum fun ω _ => by
                  split_ifs
                  · exact le_rfl
                  · exact (regionGraph (Box d m)).fkProb_nonneg (wiredPartition (Box d m)) zero_le_one le_rfl hq0 ω
            _ = 1 := (regionGraph (Box d m)).sum_fkProb_eq_one (wiredPartition (Box d m)) zero_le_one le_rfl hq0
        have h1_n : wiredArmProb d n 1 q = 1 := by
          let lastAxis : Fin d := ⟨d - 1, by omega⟩
          let yn : Site d := Function.update 0 lastAxis (n : ℤ)
          have hyn_in : yn ∈ Box d n := by
            rw [mem_Box_iff]; intro i; dsimp only [yn]
            by_cases h : i = lastAxis <;> simp [h]
          have hyn_b : yn ∈ innerBoundary (Box d n) :=
            Finset.mem_filter.mpr ⟨hyn_in, lastAxis, Or.inl fun h => by
              have := (mem_Box_iff.mp h lastAxis).2; dsimp only [stepPos, yn] at this; simp at this⟩
          have hwalk_n : ∀ (k : ℕ), k ≤ n →
              let yk : Site d := Function.update 0 lastAxis (k : ℤ)
              ∃ hyk : yk ∈ Box d n,
                (regionGraph (Box d n)).connRel freePartition (fun _ => true) ⟨0, zero_mem_Box d n⟩ ⟨yk, hyk⟩ := by
            intro k hk; induction k with
            | zero =>
              have h0 : Function.update (0 : Site d) lastAxis (0 : ℤ) = 0 := by
                funext j; by_cases h : j = lastAxis <;> simp [h]
              have h0_mem : Function.update (0 : Site d) lastAxis ((0 : ℕ) : ℤ) ∈ Box d n := by
                simpa [h0] using zero_mem_Box d n
              refine ⟨h0_mem, ?_⟩
              have heq : (⟨Function.update (0 : Site d) lastAxis ((0 : ℕ) : ℤ), h0_mem⟩ : {z // z ∈ Box d n}) =
                  ⟨0, zero_mem_Box d n⟩ := Subtype.ext (by simpa using h0)
              rw [heq]; exact Relation.EqvGen.refl _
            | succ k ih =>
              obtain ⟨hyk, hr⟩ := ih (Nat.le_of_succ_le hk)
              have hyk1_in : Function.update (0 : Site d) lastAxis ((k + 1 : ℕ) : ℤ) ∈ Box d n := by
                rw [mem_Box_iff]; intro i; by_cases h : i = lastAxis
                · subst h; simp; omega
                · simp [h]
              have hst : stepPos (Function.update (0 : Site d) lastAxis (k : ℤ)) lastAxis =
                  Function.update (0 : Site d) lastAxis ((k + 1 : ℕ) : ℤ) := by
                funext i; dsimp only [stepPos]; by_cases h : i = lastAxis
                · subst h; simp
                · simp [h]
              have he : (Function.update (0 : Site d) lastAxis (k : ℤ), lastAxis) ∈ inducedEdges (Box d n) :=
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyk, Finset.mem_univ _⟩, hst ▸ hyk1_in⟩
              have h2 : (regionGraph (Box d n)).connRel freePartition (fun _ => true)
                  ⟨Function.update (0 : Site d) lastAxis (k : ℤ), hyk⟩
                  ⟨Function.update (0 : Site d) lastAxis ((k + 1 : ℕ) : ℤ), hyk1_in⟩ :=
                Relation.EqvGen.rel _ _ (Or.inr ⟨⟨_, he⟩, rfl, Or.inl ⟨Subtype.ext rfl, Subtype.ext hst⟩⟩)
              exact ⟨hyk1_in, Relation.EqvGen.trans _ _ _ hr h2⟩
          obtain ⟨hyn_in', hrel⟩ := hwalk_n n le_rfl
          have harm_true : armn (fun _ => true) := ⟨⟨yn, hyn_in'⟩, hyn_b, hrel⟩
          have hw : ∀ ω, (regionGraph (Box d n)).fkWeight (wiredPartition (Box d n)) 1 q ω =
              if ω = (fun _ => true) then q ^ (regionGraph (Box d n)).compCount (wiredPartition (Box d n)) (fun _ => true) else 0 := by
            intro ω; unfold FinGraph.fkWeight
            by_cases h : ω = (fun _ => true)
            · subst h; simp [closedCount]
            · have hex : ∃ e, ω e = false := by
                by_contra hall; push_neg at hall; apply h; ext e; cases hω : ω e <;> simp_all
              obtain ⟨e, he⟩ := hex
              have hpos : 0 < closedCount ω := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
              simp [h, zero_pow hpos.ne']
          unfold wiredArmProb FinGraph.fkEventProb FinGraph.fkProb FinGraph.fkZ
          simp only [hw, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hqne : q ^ (regionGraph (Box d n)).compCount (wiredPartition (Box d n)) (fun _ => true) ≠ 0 := by positivity
          rw [Finset.sum_eq_single (fun _ => true)]
          · simp only [↓reduceIte, div_self hqne]
            by_cases h : ∃ y : {z : Site d // z ∈ Box d n}, y.1 ∈ innerBoundary (Box d n) ∧
                (regionGraph (Box d n)).connRel freePartition (fun _ => true) ⟨0, zero_mem_Box d n⟩ y
            · simp [h]
            · exact (h harm_true).elim
          · intro ω _ hne; simp [hne]
          · simp
        rw [h1_n]; exact hw1 N
      have hp0' : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_eq0)
      have hp1' : p < 1 := lt_of_le_of_ne hp1 hp_eq1
      -- Step B1: `armN ω → armn (restrictCfg hsub_nN ω)` via the symmetric `EqvGen` invariant!
      have harm_imp : ∀ ω, armN ω → armn (restrictCfg hsub_nN ω) := by
        intro ω ⟨y, hy_bdry, hrel⟩
        -- Symmetric invariant: `a` and `b` are connected in `B_n` OR both (if in `B_n`) reach `∂B_n` in `B_n`!
        let P (a b : {z : Site d // z ∈ Box d N}) : Prop :=
          (∃ (ha : a.1 ∈ Box d n) (hb : b.1 ∈ Box d n),
            (regionGraph (Box d n)).connRel freePartition (restrictCfg hsub_nN ω) ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
          ((∀ ha : a.1 ∈ Box d n, ∃ w : {z : Site d // z ∈ Box d n}, w.1 ∈ innerBoundary (Box d n) ∧
              (regionGraph (Box d n)).connRel freePartition (restrictCfg hsub_nN ω) ⟨a.1, ha⟩ w) ∧
           (∀ hb : b.1 ∈ Box d n, ∃ w : {z : Site d // z ∈ Box d n}, w.1 ∈ innerBoundary (Box d n) ∧
              (regionGraph (Box d n)).connRel freePartition (restrictCfg hsub_nN ω) ⟨b.1, hb⟩ w))
        have hP : ∀ a b, (regionGraph (Box d N)).connRel freePartition ω a b → P a b := by
          intro a b hr; induction hr with
          | rel u v huv =>
            rcases huv with hf | ⟨e, he, h⟩
            · have heq : u = v := hf; subst heq
              by_cases hu : u.1 ∈ Box d n
              · exact Or.inl ⟨hu, hu, Relation.EqvGen.refl _⟩
              · exact Or.inr ⟨fun h => (hu h).elim, fun h => (hu h).elim⟩
            · by_cases hu : u.1 ∈ Box d n <;> by_cases hv : v.1 ∈ Box d n
              · have he1 : e.1 ∈ inducedEdges (Box d n) := by
                  rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
                  · have hs : e.1.1 = u.1 := congrArg (fun z => z.val) h1
                    have hd : stepPos e.1.1 e.1.2 = v.1 := congrArg (fun z => z.val) h2
                    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hu, Finset.mem_univ _⟩, hd.symm ▸ hv⟩
                  · have hs : e.1.1 = v.1 := congrArg (fun z => z.val) h2
                    have hd : stepPos e.1.1 e.1.2 = u.1 := congrArg (fun z => z.val) h1
                    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hv, Finset.mem_univ _⟩, hd.symm ▸ hu⟩
                refine Or.inl ⟨hu, hv, Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he1⟩, he, ?_⟩)⟩
                rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
                · exact Or.inl ⟨Subtype.ext (congrArg (fun z => z.val) h1), Subtype.ext (congrArg (fun z => z.val) h2)⟩
                · exact Or.inr ⟨Subtype.ext (congrArg (fun z => z.val) h2), Subtype.ext (congrArg (fun z => z.val) h1)⟩
              · refine Or.inr ⟨fun _ => ⟨⟨u.1, hu⟩, ?_, Relation.EqvGen.refl _⟩, fun h => (hv h).elim⟩
                rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
                · have hstep : stepPos u.1 e.1.2 = v.1 := by
                    have hs : e.1.1 = u.1 := congrArg (fun z => z.val) h1
                    have hd : stepPos e.1.1 e.1.2 = v.1 := congrArg (fun z => z.val) h2
                    rwa [hs] at hd
                  exact Finset.mem_filter.mpr ⟨hu, e.1.2, Or.inl (hstep.symm ▸ hv)⟩
                · have hstep : Function.update u.1 e.1.2 (u.1 e.1.2 - 1) = v.1 := by
                    have hs : e.1.1 = v.1 := congrArg (fun z => z.val) h2
                    have hd : stepPos e.1.1 e.1.2 = u.1 := congrArg (fun z => z.val) h1
                    funext j; dsimp only [stepPos] at hd
                    by_cases hj : j = e.1.2
                    · subst hj; rw [Function.update_self, ← hd, Function.update_self, hs]; ring
                    · rw [Function.update_of_ne hj, ← hd, Function.update_of_ne hj, hs]
                  exact Finset.mem_filter.mpr ⟨hu, e.1.2, Or.inr (hstep.symm ▸ hv)⟩
              · refine Or.inr ⟨fun h => (hu h).elim, fun _ => ⟨⟨v.1, hv⟩, ?_, Relation.EqvGen.refl _⟩⟩
                rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
                · have hstep : Function.update v.1 e.1.2 (v.1 e.1.2 - 1) = u.1 := by
                    have hs : e.1.1 = u.1 := congrArg (fun z => z.val) h1
                    have hd : stepPos e.1.1 e.1.2 = v.1 := congrArg (fun z => z.val) h2
                    funext j; dsimp only [stepPos] at hd
                    by_cases hj : j = e.1.2
                    · subst hj; rw [Function.update_self, ← hd, Function.update_self, hs]; ring
                    · rw [Function.update_of_ne hj, ← hd, Function.update_of_ne hj, hs]
                  exact Finset.mem_filter.mpr ⟨hv, e.1.2, Or.inr (hstep.symm ▸ hu)⟩
                · have hstep : stepPos v.1 e.1.2 = u.1 := by
                    have hs : e.1.1 = v.1 := congrArg (fun z => z.val) h2
                    have hd : stepPos e.1.1 e.1.2 = u.1 := congrArg (fun z => z.val) h1
                    rwa [hs] at hd
                  exact Finset.mem_filter.mpr ⟨hv, e.1.2, Or.inl (hstep.symm ▸ hu)⟩
              · exact Or.inr ⟨fun h => (hu h).elim, fun h => (hv h).elim⟩
          | refl u =>
            by_cases hu : u.1 ∈ Box d n
            · exact Or.inl ⟨hu, hu, Relation.EqvGen.refl _⟩
            · exact Or.inr ⟨fun h => (hu h).elim, fun h => (hu h).elim⟩
          | symm _ _ _ ih =>
            rcases ih with ⟨ha, hb, hr⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨hb, ha, Relation.EqvGen.symm _ _ hr⟩
            · exact Or.inr ⟨h2, h1⟩
          | trans _ _ _ _ _ ih1 ih2 =>
            rcases ih1 with ⟨ha, hb, hr1⟩ | ⟨h1, h2⟩ <;> rcases ih2 with ⟨hb', hc, hr2⟩ | ⟨h3, h4⟩
            · exact Or.inl ⟨ha, hc, Relation.EqvGen.trans _ _ _ hr1 hr2⟩
            · exact Or.inr ⟨fun _ => by
                obtain ⟨w, hwb, hrw⟩ := h3 hb
                exact ⟨w, hwb, Relation.EqvGen.trans _ _ _ hr1 hrw⟩, h4⟩
            · exact Or.inr ⟨h1, fun hc => by
                obtain ⟨w, hwb, hrw⟩ := h2 hb'
                exact ⟨w, hwb, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hr2) hrw⟩⟩
            · exact Or.inr ⟨h1, h4⟩
        rcases hP ⟨0, zero_mem_Box d N⟩ y hrel with ⟨_, hy, hr⟩ | ⟨h0, _⟩
        · have hy_bn : y.1 ∈ innerBoundary (Box d n) := by
            rcases (Finset.mem_filter.mp hy_bdry).2 with ⟨i, hi | hi⟩
            · exact Finset.mem_filter.mpr ⟨hy, i, Or.inl fun h => hi (hsub_nN h)⟩
            · exact Finset.mem_filter.mpr ⟨hy, i, Or.inr fun h => hi (hsub_nN h)⟩
          exact ⟨⟨y.1, hy⟩, hy_bn, hr⟩
        · exact h0 (zero_mem_Box d n)
      -- Step B2: condition wired `B_N` on all edges outside `B_n` being open!
      let B (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)}) : Prop :=
        ∀ e, e.1 ∉ inducedEdges (Box d n) → ω e = true
      have hB_inc : ∀ ω₁ ω₂, ω₁ ≤ ω₂ → B ω₁ → B ω₂ := fun ω₁ ω₂ hle h1 e he => hle e (h1 e he)
      have hB_pos : 0 < (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q B := by
        unfold FinGraph.fkEventProb
        have h1_pos : 0 < (regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q (fun _ => true) :=
          div_pos ((regionGraph (Box d N)).fkWeight_pos (wiredPartition (Box d N)) hp0' hp1' hq0 _)
            ((regionGraph (Box d N)).fkZ_pos (wiredPartition (Box d N)) hp0' hp1' hq0)
        have hle : (regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q (fun _ => true) ≤
            ∑ ω, @ite ℝ (B ω) (Classical.propDecidable _)
              ((regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q ω) 0 := by
          have h1 : (regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q (fun _ => true) =
              @ite ℝ (B (fun _ => true)) (Classical.propDecidable _)
                ((regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q (fun _ => true)) 0 := by
            rw [if_pos (fun _ _ => rfl)]
          rw [h1]
          exact Finset.single_le_sum (f := fun ω => @ite ℝ (B ω) (Classical.propDecidable _)
                ((regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q ω) 0)
            (fun ω _ => by
              by_cases h : B ω
              · simp only [h, ↓reduceIte]; exact (regionGraph (Box d N)).fkProb_nonneg (wiredPartition (Box d N)) hp0 hp1 hq0 ω
              · simp only [h, ↓reduceIte]; exact le_rfl) (Finset.mem_univ _)
        exact lt_of_lt_of_le h1_pos (by convert hle)
      -- Under `B`, every vertex in `B_N \ B_n` connects to `∂B_N` via open edges outside `B_n`!
      let extendOpen (ω₁ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d n)}) :
          Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)} :=
        fun e => if h : e.1 ∈ inducedEdges (Box d n) then ω₁ ⟨e.1, h⟩ else true
      have hout_conn : ∀ (ω₁ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d n)})
          (v : {z : Site d // z ∈ Box d N}), v.1 ∉ Box d n →
          ∃ w : {z : Site d // z ∈ Box d N}, w.1 ∈ innerBoundary (Box d N) ∧
            (regionGraph (Box d N)).connRel (wiredPartition (Box d N)) (extendOpen ω₁) v w := by
        intro ω₁ v hvn
        -- Pick a coordinate `i` where `|v i| > n` and step outward along `i` until `|v i| = N`!
        have hex : ∃ i : Fin d, (n : ℤ) < v.1 i ∨ v.1 i < -(n : ℤ) := by
          by_contra hall; push_neg at hall; apply hvn; rw [mem_Box_iff]
          intro i; exact ⟨(hall i).2, (hall i).1⟩
        obtain ⟨i, hgt | hlt_i⟩ := hex
        · have hvN := (mem_Box_iff.mp v.2 i).2
          have hwalk : ∀ (k : ℕ) (y : Site d) (hy : y ∈ Box d N),
              (n : ℤ) < y i → y i + (k : ℤ) = (N : ℤ) →
              ∃ w : {z : Site d // z ∈ Box d N}, w.1 ∈ innerBoundary (Box d N) ∧
                (regionGraph (Box d N)).connRel (wiredPartition (Box d N)) (extendOpen ω₁) ⟨y, hy⟩ w := by
            intro k; induction k with
            | zero =>
              intro y hy _ heq
              refine ⟨⟨y, hy⟩, Finset.mem_filter.mpr ⟨hy, i, Or.inl fun h => by
                have := (mem_Box_iff.mp h i).2; dsimp only [stepPos] at this; simp at this; omega⟩,
                Relation.EqvGen.refl _⟩
            | succ k ih =>
              intro y hy hyn heq
              have hy' : stepPos y i ∈ Box d N := by
                rw [mem_Box_iff]; intro j; dsimp only [stepPos]
                by_cases hj : j = i
                · rw [hj, Function.update_self]; have := mem_Box_iff.mp hy i; constructor <;> omega
                · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp hy j
              have he_in : (y, i) ∈ inducedEdges (Box d N) :=
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩, hy'⟩
              have he_out : (y, i) ∉ inducedEdges (Box d n) := fun hm => by
                have hle_n : y i ≤ (n : ℤ) := (mem_Box_iff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).1 i).2
                linarith
              have hstep : (regionGraph (Box d N)).connRel (wiredPartition (Box d N)) (extendOpen ω₁)
                  ⟨y, hy⟩ ⟨stepPos y i, hy'⟩ :=
                Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(y, i), he_in⟩, by
                  dsimp only [extendOpen]; rw [dif_neg he_out], Or.inl ⟨rfl, rfl⟩⟩)
              obtain ⟨w, hwb, hr⟩ := ih (stepPos y i) hy'
                (by dsimp only [stepPos]; simp; omega)
                (by dsimp only [stepPos]; simp; omega)
              exact ⟨w, hwb, Relation.EqvGen.trans _ _ _ hstep hr⟩
          exact hwalk ((N : ℤ) - v.1 i).toNat v.1 v.2 hgt (by omega)
        · have hvN := (mem_Box_iff.mp v.2 i).1
          have hwalk : ∀ (k : ℕ) (y : Site d) (hy : y ∈ Box d N),
              y i < -(n : ℤ) → y i - (k : ℤ) = -(N : ℤ) →
              ∃ w : {z : Site d // z ∈ Box d N}, w.1 ∈ innerBoundary (Box d N) ∧
                (regionGraph (Box d N)).connRel (wiredPartition (Box d N)) (extendOpen ω₁) ⟨y, hy⟩ w := by
            intro k; induction k with
            | zero =>
              intro y hy _ heq
              refine ⟨⟨y, hy⟩, Finset.mem_filter.mpr ⟨hy, i, Or.inr fun h => by
                have := (mem_Box_iff.mp h i).1; simp at this; omega⟩,
                Relation.EqvGen.refl _⟩
            | succ k ih =>
              intro y hy hyn heq
              let y' : Site d := Function.update y i (y i - 1)
              have hy' : y' ∈ Box d N := by
                rw [mem_Box_iff]; intro j; dsimp only [y']
                by_cases hj : j = i
                · rw [hj, Function.update_self]; have := mem_Box_iff.mp hy i; constructor <;> omega
                · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp hy j
              have hsp : stepPos y' i = y := by
                funext j; dsimp only [stepPos, y']
                by_cases hj : j = i
                · subst hj; simp
                · simp [hj]
              have he_in : (y', i) ∈ inducedEdges (Box d N) :=
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy', Finset.mem_univ _⟩, hsp ▸ hy⟩
              have he_out : (y', i) ∉ inducedEdges (Box d n) := fun hm => by
                have := (mem_Box_iff.mp (Finset.mem_filter.mp hm).2 i).1; rw [hsp] at this; omega
              have hstep : (regionGraph (Box d N)).connRel (wiredPartition (Box d N)) (extendOpen ω₁)
                  ⟨y, hy⟩ ⟨y', hy'⟩ :=
                Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(y', i), he_in⟩, by
                  dsimp only [extendOpen]; rw [dif_neg he_out], Or.inr ⟨Subtype.ext rfl, Subtype.ext hsp⟩⟩)
              obtain ⟨w, hwb, hr⟩ := ih y' hy'
                (by dsimp only [y']; simp; omega)
                (by dsimp only [y']; simp; omega)
              exact ⟨w, hwb, Relation.EqvGen.trans _ _ _ hstep hr⟩
          exact hwalk (v.1 i + (N : ℤ)).toNat v.1 v.2 hlt_i (by omega)
      -- Every vertex in `∂B_n` has a neighbor in `B_N \ B_n`, so connects to `∂B_N`!
      have hbdry_conn : ∀ (ω₁ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d n)})
          (v : {z : Site d // z ∈ Box d n}), v.1 ∈ innerBoundary (Box d n) →
          ∃ w : {z : Site d // z ∈ Box d N}, w.1 ∈ innerBoundary (Box d N) ∧
            (regionGraph (Box d N)).connRel (wiredPartition (Box d N)) (extendOpen ω₁) ⟨v.1, hsub_nN v.2⟩ w := by
        intro ω₁ v hvb
        rcases (Finset.mem_filter.mp hvb).2 with ⟨i, hi | hi⟩
        · have hv_eq : v.1 i = (n : ℤ) := by
            have h1 := (mem_Box_iff.mp v.2 i).2
            have h2 : ¬ stepPos v.1 i ∈ Box d n := hi
            by_contra hne; apply h2; rw [mem_Box_iff]; intro j; dsimp only [stepPos]
            by_cases hj : j = i
            · subst hj; rw [Function.update_self]; have hmem := mem_Box_iff.mp v.2 j; constructor <;> omega
            · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp v.2 j
          have hst_N : stepPos v.1 i ∈ Box d N := by
            rw [mem_Box_iff]; intro j; dsimp only [stepPos]
            by_cases hj : j = i
            · rw [hj, Function.update_self]; have := mem_Box_iff.mp v.2 i; constructor <;> omega
            · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp (hsub_nN v.2) j
          have he_in : (v.1, i) ∈ inducedEdges (Box d N) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_nN v.2, Finset.mem_univ _⟩, hst_N⟩
          have he_out : (v.1, i) ∉ inducedEdges (Box d n) := fun hm => hi (Finset.mem_filter.mp hm).2
          have hstep : (regionGraph (Box d N)).connRel (wiredPartition (Box d N)) (extendOpen ω₁)
              ⟨v.1, hsub_nN v.2⟩ ⟨stepPos v.1 i, hst_N⟩ :=
            Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(v.1, i), he_in⟩, by
              dsimp only [extendOpen]; rw [dif_neg he_out], Or.inl ⟨rfl, rfl⟩⟩)
          obtain ⟨w, hwb, hr⟩ := hout_conn ω₁ ⟨stepPos v.1 i, hst_N⟩ hi
          exact ⟨w, hwb, Relation.EqvGen.trans _ _ _ hstep hr⟩
        · have hv_eq : v.1 i = -(n : ℤ) := by
            have h1 := (mem_Box_iff.mp v.2 i).1
            have h2 : ¬ Function.update v.1 i (v.1 i - 1) ∈ Box d n := hi
            by_contra hne; apply h2; rw [mem_Box_iff]; intro j
            by_cases hj : j = i
            · subst hj; rw [Function.update_self]; have hmem := mem_Box_iff.mp v.2 j; constructor <;> omega
            · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp v.2 j
          let y' : Site d := Function.update v.1 i (v.1 i - 1)
          have hy'_N : y' ∈ Box d N := by
            rw [mem_Box_iff]; intro j; dsimp only [y']
            by_cases hj : j = i
            · rw [hj, Function.update_self]; have := mem_Box_iff.mp v.2 i; constructor <;> omega
            · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp (hsub_nN v.2) j
          have hsp : stepPos y' i = v.1 := by
            funext j; dsimp only [stepPos, y']; by_cases hj : j = i <;> simp [hj]
          have he_in : (y', i) ∈ inducedEdges (Box d N) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy'_N, Finset.mem_univ _⟩, hsp ▸ hsub_nN v.2⟩
          have he_out : (y', i) ∉ inducedEdges (Box d n) := fun hm => hi (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).1
          have hstep : (regionGraph (Box d N)).connRel (wiredPartition (Box d N)) (extendOpen ω₁)
              ⟨v.1, hsub_nN v.2⟩ ⟨y', hy'_N⟩ :=
            Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(y', i), he_in⟩, by
              dsimp only [extendOpen]; rw [dif_neg he_out], Or.inr ⟨Subtype.ext rfl, Subtype.ext hsp⟩⟩)
          obtain ⟨w, hwb, hr⟩ := hout_conn ω₁ ⟨y', hy'_N⟩ hi
          exact ⟨w, hwb, Relation.EqvGen.trans _ _ _ hstep hr⟩
      -- Therefore `compCount_{B_N, wired}(extendOpen ω₁) = compCount_{B_n, wired}(ω₁)`!
      have hcomp_eq : ∀ ω₁ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d n)},
          (regionGraph (Box d N)).compCount (wiredPartition (Box d N)) (extendOpen ω₁) =
          (regionGraph (Box d n)).compCount (wiredPartition (Box d n)) ω₁ := by
        intro ω₁
        letI : DecidableRel ((regionGraph (Box d N)).connSetoid (wiredPartition (Box d N)) (extendOpen ω₁)).r := Classical.decRel _
        letI : DecidableRel ((regionGraph (Box d n)).connSetoid (wiredPartition (Box d n)) ω₁).r := Classical.decRel _
        -- Choose a canonical boundary vertex `b₀ ∈ ∂B_n` (exists since `d ≥ 3`!).
        let lastAxis : Fin d := ⟨d - 1, by omega⟩
        let b₀_site : Site d := Function.update 0 lastAxis (n : ℤ)
        have hb₀_in : b₀_site ∈ Box d n := by
          rw [mem_Box_iff]; intro i; by_cases h : i = lastAxis <;> simp [b₀_site, h]
        have hb₀_b : b₀_site ∈ innerBoundary (Box d n) :=
          Finset.mem_filter.mpr ⟨hb₀_in, lastAxis, Or.inl fun h => by
            have := (mem_Box_iff.mp h lastAxis).2; dsimp only [stepPos, b₀_site] at this; simp at this⟩
        let b₀ : {z : Site d // z ∈ Box d n} := ⟨b₀_site, hb₀_in⟩
        obtain ⟨w₀, hw₀_b, hw₀_rel⟩ := hbdry_conn ω₁ b₀ hb₀_b
        -- Map `v ∈ B_n` to `v`, and `v ∈ B_N \ B_n` to `b₀`!
        have hlift : ∀ (a b : {z : Site d // z ∈ Box d n}),
            (regionGraph (Box d n)).connRel (wiredPartition (Box d n)) ω₁ a b →
            (regionGraph (Box d N)).connRel (wiredPartition (Box d N)) (extendOpen ω₁)
              ⟨a.1, hsub_nN a.2⟩ ⟨b.1, hsub_nN b.2⟩ := by
          intro a b hr; induction hr with
          | rel u v huv =>
            rcases huv with hw | ⟨e, he, h⟩
            · rcases hw with rfl | ⟨hu, hv⟩
              · exact Relation.EqvGen.refl _
              · obtain ⟨wu, hwu, hru⟩ := hbdry_conn ω₁ u hu
                obtain ⟨wv, hwv, hrv⟩ := hbdry_conn ω₁ v hv
                have hmid : (regionGraph (Box d N)).connRel (wiredPartition (Box d N)) (extendOpen ω₁) wu wv :=
                  Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨hwu, hwv⟩))
                exact Relation.EqvGen.trans _ _ _ hru (Relation.EqvGen.trans _ _ _ hmid (Relation.EqvGen.symm _ _ hrv))
            · have he2 := inducedEdges_subset hsub_nN e.2
              have hωe : extendOpen ω₁ ⟨e.1, he2⟩ = true := by dsimp only [extendOpen]; rw [dif_pos e.2]; exact he
              rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
              · exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he2⟩, hωe, Or.inl
                  ⟨Subtype.ext (congrArg (fun z => z.val) h1), Subtype.ext (congrArg (fun z => z.val) h2)⟩⟩)
              · exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he2⟩, hωe, Or.inr
                  ⟨Subtype.ext (congrArg (fun z => z.val) h2), Subtype.ext (congrArg (fun z => z.val) h1)⟩⟩)
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        let proj (v : {z : Site d // z ∈ Box d N}) : {z : Site d // z ∈ Box d n} :=
          if h : v.1 ∈ Box d n then ⟨v.1, h⟩ else b₀
        have hproj_rel : ∀ (a b : {z : Site d // z ∈ Box d N}),
            (regionGraph (Box d N)).connRel (wiredPartition (Box d N)) (extendOpen ω₁) a b →
            (regionGraph (Box d n)).connRel (wiredPartition (Box d n)) ω₁ (proj a) (proj b) := by
          intro a b hr; induction hr with
          | rel u v huv =>
            rcases huv with hw | ⟨e, he, h⟩
            · rcases hw with rfl | ⟨hu, hv⟩
              · exact Relation.EqvGen.refl _
              · have hun : u.1 ∉ Box d n := fun hm => by
                  rcases (Finset.mem_filter.mp hu).2 with ⟨i, hi | hi⟩
                  · apply hi; rw [mem_Box_iff]; intro j; dsimp only [stepPos]
                    have := mem_Box_iff.mp hm i; by_cases hj : j = i
                    · rw [hj, Function.update_self]; constructor <;> omega
                    · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp (hsub_nN hm) j
                  · apply hi; rw [mem_Box_iff]; intro j
                    have := mem_Box_iff.mp hm i; by_cases hj : j = i
                    · rw [hj, Function.update_self]; constructor <;> omega
                    · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp (hsub_nN hm) j
                have hvn : v.1 ∉ Box d n := fun hm => by
                  rcases (Finset.mem_filter.mp hv).2 with ⟨i, hi | hi⟩
                  · apply hi; rw [mem_Box_iff]; intro j; dsimp only [stepPos]
                    have := mem_Box_iff.mp hm i; by_cases hj : j = i
                    · rw [hj, Function.update_self]; constructor <;> omega
                    · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp (hsub_nN hm) j
                  · apply hi; rw [mem_Box_iff]; intro j
                    have := mem_Box_iff.mp hm i; by_cases hj : j = i
                    · rw [hj, Function.update_self]; constructor <;> omega
                    · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp (hsub_nN hm) j
                dsimp only [proj]; rw [dif_neg hun, dif_neg hvn]; exact Relation.EqvGen.refl _
            · by_cases hu : u.1 ∈ Box d n <;> by_cases hv : v.1 ∈ Box d n
              · have he1 : e.1 ∈ inducedEdges (Box d n) := by
                  rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
                  · have hs : e.1.1 = u.1 := congrArg (fun z => z.val) h1
                    have hd : stepPos e.1.1 e.1.2 = v.1 := congrArg (fun z => z.val) h2
                    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hu, Finset.mem_univ _⟩, hd.symm ▸ hv⟩
                  · have hs : e.1.1 = v.1 := congrArg (fun z => z.val) h2
                    have hd : stepPos e.1.1 e.1.2 = u.1 := congrArg (fun z => z.val) h1
                    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hv, Finset.mem_univ _⟩, hd.symm ▸ hu⟩
                have hωe : ω₁ ⟨e.1, he1⟩ = true := by dsimp only [extendOpen] at he; rwa [dif_pos he1] at he
                dsimp only [proj]; rw [dif_pos hu, dif_pos hv]
                rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
                · exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he1⟩, hωe, Or.inl
                    ⟨Subtype.ext (congrArg (fun z => z.val) h1), Subtype.ext (congrArg (fun z => z.val) h2)⟩⟩)
                · exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he1⟩, hωe, Or.inr
                    ⟨Subtype.ext (congrArg (fun z => z.val) h2), Subtype.ext (congrArg (fun z => z.val) h1)⟩⟩)
              · have hub : u.1 ∈ innerBoundary (Box d n) := by
                  rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
                  · have hst : stepPos u.1 e.1.2 = v.1 := by
                      have hs : e.1.1 = u.1 := congrArg (fun z => z.val) h1
                      have hd : stepPos e.1.1 e.1.2 = v.1 := congrArg (fun z => z.val) h2
                      rwa [hs] at hd
                    exact Finset.mem_filter.mpr ⟨hu, e.1.2, Or.inl (hst.symm ▸ hv)⟩
                  · have hst : Function.update u.1 e.1.2 (u.1 e.1.2 - 1) = v.1 := by
                      have hs : e.1.1 = v.1 := congrArg (fun z => z.val) h2
                      have hd : stepPos e.1.1 e.1.2 = u.1 := congrArg (fun z => z.val) h1
                      funext j; dsimp only [stepPos] at hd; by_cases hj : j = e.1.2
                      · subst hj; rw [Function.update_self, ← hd, Function.update_self, hs]; ring
                      · rw [Function.update_of_ne hj, ← hd, Function.update_of_ne hj, hs]
                    exact Finset.mem_filter.mpr ⟨hu, e.1.2, Or.inr (hst.symm ▸ hv)⟩
                dsimp only [proj]; rw [dif_pos hu, dif_neg hv]
                exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨hub, hb₀_b⟩))
              · have hvb : v.1 ∈ innerBoundary (Box d n) := by
                  rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
                  · have hst : Function.update v.1 e.1.2 (v.1 e.1.2 - 1) = u.1 := by
                      have hs : e.1.1 = u.1 := congrArg (fun z => z.val) h1
                      have hd : stepPos e.1.1 e.1.2 = v.1 := congrArg (fun z => z.val) h2
                      funext j; dsimp only [stepPos] at hd; by_cases hj : j = e.1.2
                      · subst hj; rw [Function.update_self, ← hd, Function.update_self, hs]; ring
                      · rw [Function.update_of_ne hj, ← hd, Function.update_of_ne hj, hs]
                    exact Finset.mem_filter.mpr ⟨hv, e.1.2, Or.inr (hst.symm ▸ hu)⟩
                  · have hst : stepPos v.1 e.1.2 = u.1 := by
                      have hs : e.1.1 = v.1 := congrArg (fun z => z.val) h2
                      have hd : stepPos e.1.1 e.1.2 = u.1 := congrArg (fun z => z.val) h1
                      rwa [hs] at hd
                    exact Finset.mem_filter.mpr ⟨hv, e.1.2, Or.inl (hst.symm ▸ hu)⟩
                dsimp only [proj]; rw [dif_neg hu, dif_pos hv]
                exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨hb₀_b, hvb⟩))
              · dsimp only [proj]; rw [dif_neg hu, dif_neg hv]; exact Relation.EqvGen.refl _
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        let eqv : Quotient ((regionGraph (Box d N)).connSetoid (wiredPartition (Box d N)) (extendOpen ω₁)) ≃
            Quotient ((regionGraph (Box d n)).connSetoid (wiredPartition (Box d n)) ω₁) :=
          { toFun := Quotient.lift (fun v => Quotient.mk _ (proj v)) fun a b h => Quotient.sound (hproj_rel a b h)
            invFun := Quotient.lift (fun u => Quotient.mk _ ⟨u.1, hsub_nN u.2⟩) fun a b h => Quotient.sound (hlift a b h)
            left_inv := fun q => Quotient.inductionOn q fun v => by
              apply Quotient.sound; dsimp only [proj]
              by_cases hv : v.1 ∈ Box d n
              · simp [dif_pos hv]
              · simp only [dif_neg hv]
                obtain ⟨wv, hwv, hrv⟩ := hout_conn ω₁ v hv
                have hmid : (regionGraph (Box d N)).connRel (wiredPartition (Box d N)) (extendOpen ω₁) w₀ wv :=
                  Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨hw₀_b, hwv⟩))
                exact Relation.EqvGen.trans _ _ _ hw₀_rel
                  (Relation.EqvGen.trans _ _ _ hmid (Relation.EqvGen.symm _ _ hrv))
            right_inv := fun q => Quotient.inductionOn q fun u => by
              apply Quotient.sound; dsimp only [proj]; rw [dif_pos u.2] }
        exact Fintype.card_congr eqv
      -- Weight factorization and exact conditioning identity under `B`.
      let c_out : ℕ := (inducedEdges (Box d N) \ inducedEdges (Box d n)).card
      have hweight_ext : ∀ ω₁ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d n)},
          (regionGraph (Box d N)).fkWeight (wiredPartition (Box d N)) p q (extendOpen ω₁) =
          p ^ c_out * (regionGraph (Box d n)).fkWeight (wiredPartition (Box d n)) p q ω₁ := by
        intro ω₁; unfold FinGraph.fkWeight; rw [hcomp_eq ω₁]
        have hclosed : closedCount (extendOpen ω₁) = closedCount ω₁ := by
          unfold closedCount
          refine Finset.card_bij (fun e _ => ⟨e.1, by
            have := (Finset.mem_filter.mp ‹_›).2; dsimp only [extendOpen] at this
            by_contra hn; rw [dif_neg hn] at this; cases this⟩) ?_ ?_ ?_
          · intro e he
            have h := (Finset.mem_filter.mp he).2; dsimp only [extendOpen] at h
            have he1 : e.1 ∈ inducedEdges (Box d n) := by by_contra hn; rw [dif_neg hn] at h; cases h
            rw [dif_pos he1] at h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          · intro e₁ _ e₂ _ heq; apply Subtype.ext; exact congrArg (fun x => x.val) heq
          · intro e he
            refine ⟨⟨e.1, inducedEdges_subset hsub_nN e.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
            dsimp only [extendOpen]; rw [dif_pos e.2]; exact (Finset.mem_filter.mp he).2
        have hopen : openCount (extendOpen ω₁) = openCount ω₁ + c_out := by
          have h1 := openCount_add_closedCount (extendOpen ω₁)
          have h2 := openCount_add_closedCount ω₁
          rw [hclosed] at h1
          have hcard : Fintype.card {e : LatticeEdge d // e ∈ inducedEdges (Box d N)} =
              Fintype.card {e : LatticeEdge d // e ∈ inducedEdges (Box d n)} + c_out := by
            simp only [Fintype.card_coe, c_out]
            have := Finset.card_sdiff_add_card_eq_card (inducedEdges_subset hsub_nN); omega
          omega
        rw [hopen, hclosed, pow_add]; ring
      have hcond_eq : (∑ ω, if B ω then (regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q ω *
            (if armn (restrictCfg hsub_nN ω) then (1 : ℝ) else 0) else 0) /
          (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q B =
          wiredArmProb d n p q := by
        have hbij : ∀ (g : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)} → ℝ),
            (∑ ω, if B ω then g ω else 0) =
            ∑ ω₁ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d n)}, g (extendOpen ω₁) := by
          intro g; rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun ω _ => restrictCfg hsub_nN ω) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro ω₁ h1 ω₂ h2 heq
            have hb1 := (Finset.mem_filter.mp h1).2; have hb2 := (Finset.mem_filter.mp h2).2
            funext e; by_cases he1 : e.1 ∈ inducedEdges (Box d n)
            · exact congrFun heq ⟨e.1, he1⟩
            · rw [hb1 e he1, hb2 e he1]
          · intro ω₁ _
            refine ⟨extendOpen ω₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => by
              dsimp only [extendOpen]; rw [dif_neg he]⟩, ?_⟩
            funext e; dsimp only [restrictCfg, extendOpen]; rw [dif_pos e.2]
          · intro ω hω; have hb := (Finset.mem_filter.mp hω).2
            congr 1; funext e; dsimp only [extendOpen, restrictCfg]
            by_cases he1 : e.1 ∈ inducedEdges (Box d n)
            · rw [dif_pos he1]
            · rw [dif_neg he1, hb e he1]
        have hden_eq : (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q B =
            ∑ ω₁ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d n)},
              (regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q (extendOpen ω₁) := by
          calc (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q B
              = ∑ ω, if B ω then (regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q ω else 0 := by
                  unfold FinGraph.fkEventProb
                  exact Finset.sum_congr rfl fun ω _ => by by_cases h : B ω <;> simp [h]
            _ = _ := hbij _
        rw [hbij, hden_eq]
        have hZ_pos := (regionGraph (Box d N)).fkZ_pos (wiredPartition (Box d N)) hp0' hp1' hq0
        have hres : ∀ ω₁, restrictCfg hsub_nN (extendOpen ω₁) = ω₁ := fun ω₁ => by
          funext e; dsimp only [restrictCfg, extendOpen]; rw [dif_pos e.2]
        unfold FinGraph.fkProb
        simp_rw [hweight_ext, hres]
        rw [show (∑ ω₁, p ^ c_out * (regionGraph (Box d n)).fkWeight (wiredPartition (Box d n)) p q ω₁ /
              (regionGraph (Box d N)).fkZ (wiredPartition (Box d N)) p q *
              if armn ω₁ then (1 : ℝ) else 0) =
            (p ^ c_out / (regionGraph (Box d N)).fkZ (wiredPartition (Box d N)) p q) *
              ∑ ω₁, if armn ω₁ then (regionGraph (Box d n)).fkWeight (wiredPartition (Box d n)) p q ω₁ else 0 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω₁ _ => by
            by_cases h : armn ω₁ <;> simp [h] <;> ring]
        rw [show (∑ ω₁, p ^ c_out * (regionGraph (Box d n)).fkWeight (wiredPartition (Box d n)) p q ω₁ /
              (regionGraph (Box d N)).fkZ (wiredPartition (Box d N)) p q) =
            (p ^ c_out / (regionGraph (Box d N)).fkZ (wiredPartition (Box d N)) p q) *
              ∑ ω₁, (regionGraph (Box d n)).fkWeight (wiredPartition (Box d n)) p q ω₁ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω₁ _ => by ring]
        have hfac_ne : p ^ c_out / (regionGraph (Box d N)).fkZ (wiredPartition (Box d N)) p q ≠ 0 :=
          (div_pos (pow_pos hp0' _) hZ_pos).ne'
        rw [mul_div_mul_left _ _ hfac_ne, Finset.sum_div]
        unfold wiredArmProb FinGraph.fkEventProb FinGraph.fkProb FinGraph.fkZ
        exact Finset.sum_congr rfl fun ω₁ _ => by
          by_cases h : armn ω₁
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h, zero_div]
      -- Holley: `φ^1_{B_N}(armn ∘ restrict) ≤ φ^1_{B_N}(armn ∘ restrict | B)`.
      let μ := (regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q
      let ν (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)}) : ℝ :=
        if B ω then μ ω / (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q B else 0
      have hμ_nn : ∀ ω, 0 ≤ μ ω := (regionGraph (Box d N)).fkProb_nonneg (wiredPartition (Box d N)) hp0 hp1 hq0
      have hν_nn : ∀ ω, 0 ≤ ν ω := fun ω => by
        dsimp only [ν]; split_ifs
        · exact div_nonneg (hμ_nn ω) hB_pos.le
        · exact le_rfl
      have hμ_sum : ∑ ω, μ ω = 1 := (regionGraph (Box d N)).sum_fkProb_eq_one (wiredPartition (Box d N)) hp0 hp1 hq0
      have hν_sum : ∑ ω, ν ω = 1 := by
        dsimp only [ν]
        calc _ = (∑ ω, if B ω then μ ω else 0) /
                (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q B := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
          _ = (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q B /
              (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q B := by
              unfold FinGraph.fkEventProb; congr 1
              refine Finset.sum_congr rfl fun ω _ => ?_
              by_cases h : B ω
              · simp [h, μ]
              · simp [h]
          _ = 1 := div_self hB_pos.ne'
      have hZ_pos := (regionGraph (Box d N)).fkZ_pos (wiredPartition (Box d N)) hp0' hp1' hq0
      have hcond : ∀ ω₁ ω₂, μ ω₁ * ν ω₂ ≤ ν (cfgMax ω₁ ω₂) * μ (cfgMin ω₁ ω₂) := by
        intro ω₁ ω₂; dsimp only [μ, ν]
        by_cases h2 : B ω₂
        · have hmax : B (cfgMax ω₁ ω₂) :=
            hB_inc ω₂ (cfgMax ω₁ ω₂) (fun e he => by simp only [cfgMax, Bool.or_eq_true]; exact Or.inr he) h2
          rw [if_pos h2, if_pos hmax]; unfold FinGraph.fkProb
          have hden_pos : 0 < (regionGraph (Box d N)).fkZ (wiredPartition (Box d N)) p q *
              (regionGraph (Box d N)).fkZ (wiredPartition (Box d N)) p q *
              (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q B :=
            mul_pos (mul_pos hZ_pos hZ_pos) hB_pos
          have hL : (regionGraph (Box d N)).fkWeight (wiredPartition (Box d N)) p q ω₁ /
                (regionGraph (Box d N)).fkZ (wiredPartition (Box d N)) p q *
                ((regionGraph (Box d N)).fkWeight (wiredPartition (Box d N)) p q ω₂ /
                  (regionGraph (Box d N)).fkZ (wiredPartition (Box d N)) p q /
                  (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q B) =
              (regionGraph (Box d N)).fkWeight (wiredPartition (Box d N)) p q ω₁ *
                (regionGraph (Box d N)).fkWeight (wiredPartition (Box d N)) p q ω₂ /
                ((regionGraph (Box d N)).fkZ (wiredPartition (Box d N)) p q *
                  (regionGraph (Box d N)).fkZ (wiredPartition (Box d N)) p q *
                  (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q B) := by field_simp
          have hR : (regionGraph (Box d N)).fkWeight (wiredPartition (Box d N)) p q (cfgMax ω₁ ω₂) /
                (regionGraph (Box d N)).fkZ (wiredPartition (Box d N)) p q /
                (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q B *
                ((regionGraph (Box d N)).fkWeight (wiredPartition (Box d N)) p q (cfgMin ω₁ ω₂) /
                  (regionGraph (Box d N)).fkZ (wiredPartition (Box d N)) p q) =
              (regionGraph (Box d N)).fkWeight (wiredPartition (Box d N)) p q (cfgMax ω₁ ω₂) *
                (regionGraph (Box d N)).fkWeight (wiredPartition (Box d N)) p q (cfgMin ω₁ ω₂) /
                ((regionGraph (Box d N)).fkZ (wiredPartition (Box d N)) p q *
                  (regionGraph (Box d N)).fkZ (wiredPartition (Box d N)) p q *
                  (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q B) := by field_simp
          rw [hL, hR]
          exact div_le_div_of_nonneg_right
            ((regionGraph (Box d N)).fkWeight_holley le_rfl hp0' le_rfl hp1' hq ω₁ ω₂) hden_pos.le
        · rw [if_neg h2, mul_zero]
          exact mul_nonneg (by
            split_ifs
            · exact div_nonneg (hμ_nn _) hB_pos.le
            · exact le_rfl) (hμ_nn _)
      let f : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)} → ℝ :=
        fun ω => if armn (restrictCfg hsub_nN ω) then 1 else 0
      have hf_inc : IsIncreasing f := fun ω₁ ω₂ hle => by
        dsimp only [f]
        by_cases h1 : armn (restrictCfg hsub_nN ω₁)
        · obtain ⟨y, hyb, hr⟩ := h1
          have hmono : ∀ a b, (regionGraph (Box d n)).connRel freePartition (restrictCfg hsub_nN ω₁) a b →
              (regionGraph (Box d n)).connRel freePartition (restrictCfg hsub_nN ω₂) a b := by
            intro a b h; induction h with
            | rel u v huv =>
              rcases huv with hf | ⟨e, he, h'⟩
              · exact Relation.EqvGen.rel u v (Or.inl hf)
              · exact Relation.EqvGen.rel u v (Or.inr ⟨e, hle _ he, h'⟩)
            | refl u => exact Relation.EqvGen.refl u
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
          have h2 : armn (restrictCfg hsub_nN ω₂) := ⟨y, hyb, hmono _ _ hr⟩
          rw [if_pos ⟨y, hyb, hr⟩, if_pos h2]
        · rw [if_neg h1]; split_ifs <;> norm_num
      have hhol := FinGraph.holley_inequality hμ_nn hν_nn hμ_sum hν_sum hcond hf_inc
      calc wiredArmProb d N p q
          ≤ ∑ ω, μ ω * f ω := by
            unfold wiredArmProb FinGraph.fkEventProb
            refine Finset.sum_le_sum fun ω _ => ?_
            dsimp only [μ, f]
            by_cases h : armN ω
            · rw [if_pos h, if_pos (harm_imp ω h), mul_one]
            · rw [if_neg h]; exact mul_nonneg (hμ_nn ω) (by split_ifs <;> norm_num)
        _ ≤ ∑ ω, ν ω * f ω := hhol
        _ = (∑ ω, if B ω then μ ω * f ω else 0) /
              (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q B := by
            dsimp only [ν]; rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        _ = wiredArmProb d n p q := hcond_eq
    have hge_c_all : ∀ n : ℕ, c ≤ wiredArmProb d n p q := by
      intro n
      by_cases hn : L ≤ n ∧ 1 ≤ n
      · exact hge_c n hn.1 hn.2
      · let N := max L 1
        have hnN : n ≤ N := by omega
        exact (hge_c N (le_max_left L 1) (le_max_right L 1)).trans (hwired_anti hnN)
    have hc_le_theta : c ≤ theta d p q := by
      unfold theta
      apply le_csInf (s := {r : ℝ | ∃ n : ℕ, r = wiredArmProb d n p q})
      · exact ⟨wiredArmProb d 0 p q, 0, rfl⟩
      rintro r ⟨n, rfl⟩
      exact hge_c_all n
    exact lt_of_lt_of_le hc_pos hc_le_theta
  exact csInf_le_csInf hbulk_bdd ⟨1, h1_mem⟩ hsub_sets

/-! ### Complete Theorem `main` (**T1**) and Supercritical Flow Lower Bound (**C1**) -/

/-- **Theorem `main`, Part T1 (`\hat{p}_c(q,d) = p_c(q,d)`)**:
For every integer `d ≥ 3` and every real `q ≥ 1`, the free two-dimensional slab threshold
`phat_c d q` equals the wired bulk threshold `pc d q`, using the exact verbatim definitions
of `Slab`, `Box`, `pc`, `phat_c`, `theta`, `wiredArmProb`, and `slabFreeConnProb` from
`FkSlab.Defs` / `question.md`. -/
theorem phat_c_eq_pc {d : ℕ} (hd : 3 ≤ d) {q : ℝ} (hq : 1 ≤ q) :
    phat_c d q = pc d q :=
  le_antisymm
    (phat_c_le_pc_of_seed hd hq fun _ _ h1 h2 _ _ h5 h6 h7 =>
      exists_seed_scale hd hq h1 h2 h5 h6 h7)
    (pc_le_phat_c hd hq)

/-! #### Open walks, finite-horizon flow `G_k^{(M)}`, and **C1** -/

/-- An explicit open walk from `u` to `v` in a finite graph `G` under configuration `ω`. -/
inductive OpenWalk {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ω : Config E) : V → V → List E → Prop
  | nil (u : V) : OpenWalk G ω u u []
  | cons {u w v : V} {e : E} {es : List E}
      (hopen : ω e = true)
      (hend : (G.src e = u ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = u))
      (hrest : OpenWalk G ω w v es) :
      OpenWalk G ω u v (e :: es)

private lemma OpenWalk.append {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : FinGraph V E} {ω : Config E} {u w v : V} {γ₁ γ₂ : List E}
    (h1 : OpenWalk G ω u w γ₁) (h2 : OpenWalk G ω w v γ₂) :
    OpenWalk G ω u v (γ₁ ++ γ₂) := by
  induction h1 with
  | nil _ => simpa using h2
  | cons ho he _ ih => exact OpenWalk.cons ho he (ih h2)

private lemma OpenWalk.reverse {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : FinGraph V E} {ω : Config E} {u v : V} {γ : List E}
    (h : OpenWalk G ω u v γ) : ∃ γ', OpenWalk G ω v u γ' ∧ ∀ e ∈ γ', e ∈ γ := by
  induction h with
  | nil u => exact ⟨[], OpenWalk.nil u, fun _ h => h⟩
  | @cons u w v e es ho he _ ih =>
    obtain ⟨γ', hγ', hsub⟩ := ih
    have hrev : OpenWalk G ω w u [e] :=
      OpenWalk.cons ho (he.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h1, h2⟩)) (OpenWalk.nil u)
    exact ⟨γ' ++ [e], hγ'.append hrev, fun e' he' => by
      rcases List.mem_append.mp he' with h' | h'
      · exact List.mem_cons_of_mem e (hsub e' h')
      · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h'))⟩

private lemma connRel_exists_openWalk {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ω : Config E) {u v : V}
    (h : G.connRel freePartition ω u v) : ∃ γ : List E, OpenWalk G ω u v γ := by
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | ⟨e, ho, he⟩
    · exact ⟨[], OpenWalk.nil x⟩
    · exact ⟨[e], OpenWalk.cons ho he (OpenWalk.nil y)⟩
  | refl x => exact ⟨[], OpenWalk.nil x⟩
  | symm _ _ _ ih =>
    obtain ⟨γ, hγ⟩ := ih
    obtain ⟨γ', hγ', _⟩ := hγ.reverse
    exact ⟨γ', hγ'⟩
  | trans _ _ _ _ _ ih1 ih2 =>
    obtain ⟨γ₁, h1⟩ := ih1
    obtain ⟨γ₂, h2⟩ := ih2
    exact ⟨γ₁ ++ γ₂, h1.append h2⟩

private lemma OpenWalk.map_sub {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    {ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂}}
    {u v : {x : Site d // x ∈ Λ₁}} {γ : List {e : LatticeEdge d // e ∈ inducedEdges Λ₁}}
    (h : OpenWalk (regionGraph Λ₁) (restrictCfg hsub ω) u v γ) :
    OpenWalk (regionGraph Λ₂) ω ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩
      (γ.map fun e => (⟨e.1, inducedEdges_mono hsub e.2⟩ : {e : LatticeEdge d // e ∈ inducedEdges Λ₂})) := by
  induction h with
  | nil u => exact OpenWalk.nil (⟨u.1, hsub u.2⟩ : {x : Site d // x ∈ Λ₂})
  | @cons u w v e es ho he _ ih =>
    have he' : ((regionGraph Λ₂).src ⟨e.1, inducedEdges_mono hsub e.2⟩ = ⟨u.1, hsub u.2⟩ ∧
          (regionGraph Λ₂).dst ⟨e.1, inducedEdges_mono hsub e.2⟩ = ⟨w.1, hsub w.2⟩) ∨
        ((regionGraph Λ₂).src ⟨e.1, inducedEdges_mono hsub e.2⟩ = ⟨w.1, hsub w.2⟩ ∧
          (regionGraph Λ₂).dst ⟨e.1, inducedEdges_mono hsub e.2⟩ = ⟨u.1, hsub u.2⟩) := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext (by simpa [regionGraph] using congrArg Subtype.val h1),
          Subtype.ext (by simpa [regionGraph] using congrArg Subtype.val h2)⟩
      · exact Or.inr ⟨Subtype.ext (by simpa [regionGraph] using congrArg Subtype.val h1),
          Subtype.ext (by simpa [regionGraph] using congrArg Subtype.val h2)⟩
    exact OpenWalk.cons ho he' ih

private lemma OpenWalk.nonempty_of_ne {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : FinGraph V E} {ω : Config E} {u v : V} {γ : List E}
    (h : OpenWalk G ω u v γ) (hne : u ≠ v) : γ ≠ [] := by
  cases h with
  | nil _ => exact (hne rfl).elim
  | cons _ _ _ => simp

/-- A nonempty open walk in `Box d M` starting in `Box d k` and ending on `∂ Box d M`. -/
def isCrossingPath (d k M : ℕ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d M)})
    (γ : List {e : LatticeEdge d // e ∈ inducedEdges (Box d M)}) : Prop :=
  γ ≠ [] ∧ ∃ (u v : {x : Site d // x ∈ Box d M}),
    u.1 ∈ Box d k ∧ v.1 ∈ innerBoundary (Box d M) ∧
    OpenWalk (regionGraph (Box d M)) ω u v γ

/-- Finite-horizon maximum number `G_k^{(M)}(ω)` of pairwise edge-disjoint open crossings
from `Box d k` to `∂ Box d M` inside `Box d M`. -/
noncomputable def maxEdgeDisjointPaths (d k M : ℕ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d M)}) : ℕ :=
  sSup {m : ℕ | ∃ P : Finset (List {e : LatticeEdge d // e ∈ inducedEdges (Box d M)}),
    P.card = m ∧ (∀ γ ∈ P, isCrossingPath d k M ω γ) ∧
    (∀ γ₁ ∈ P, ∀ γ₂ ∈ P, γ₁ ≠ γ₂ → ∀ e, e ∈ γ₁ → e ∉ γ₂)}

/-- Translation invariance of free FK connectivity probability on finite lattice regions. -/
private lemma translateRegion_free_conn_eq {d : ℕ} (v : Site d) (Λ : Finset (Site d))
    (p q : ℝ) {x y : Site d} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    (regionGraph (translateRegion v Λ)).fkEventProb freePartition p q
      (fun ω => (regionGraph (translateRegion v Λ)).connRel freePartition ω
        ⟨v + x, mem_translateRegion_iff.mpr (by simpa using hx)⟩
        ⟨v + y, mem_translateRegion_iff.mpr (by simpa using hy)⟩) =
    (regionGraph Λ).fkEventProb freePartition p q
      (fun ω => (regionGraph Λ).connRel freePartition ω ⟨x, hx⟩ ⟨y, hy⟩) := by
  classical
  have hmem_tr : ∀ {a : Site d}, a ∈ Λ → v + a ∈ translateRegion v Λ := fun ha =>
    mem_translateRegion_iff.mpr (by simpa using ha)
  let vEq : {z : Site d // z ∈ Λ} ≃ {z : Site d // z ∈ translateRegion v Λ} :=
    { toFun := fun z => ⟨v + z.1, hmem_tr z.2⟩
      invFun := fun z => ⟨z.1 - v, by
        have := mem_translateRegion_iff.mp z.2; exact this⟩
      left_inv := fun z => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp) }
  have hmem_e : ∀ (e : LatticeEdge d), e ∈ inducedEdges Λ ↔ (v + e.1, e.2) ∈ inducedEdges (translateRegion v Λ) := by
    intro ⟨u, i⟩
    have hst : stepPos (v + u) i = v + stepPos u i := by
      funext j; dsimp only [stepPos, Pi.add_apply]; by_cases hj : j = i <;> simp [hj, add_assoc]
    constructor
    · intro h
      have h1 := Finset.mem_filter.mp h
      have h2 := (Finset.mem_product.mp h1.1).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem_tr h2, Finset.mem_univ _⟩, ?_⟩
      dsimp only; rw [hst]; exact hmem_tr h1.2
    · intro h
      have h1 := Finset.mem_filter.mp h
      have h2 := (Finset.mem_product.mp h1.1).1
      have h3 : stepPos u i ∈ Λ := by
        have := h1.2; dsimp only at this; rw [hst] at this
        simpa using mem_translateRegion_iff.mp this
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simpa using mem_translateRegion_iff.mp h2, Finset.mem_univ _⟩, h3⟩
  let eEq : {e : LatticeEdge d // e ∈ inducedEdges Λ} ≃
      {e : LatticeEdge d // e ∈ inducedEdges (translateRegion v Λ)} :=
    { toFun := fun e => ⟨(v + e.1.1, e.1.2), (hmem_e e.1).mp e.2⟩
      invFun := fun e => ⟨(e.1.1 - v, e.1.2), (hmem_e (e.1.1 - v, e.1.2)).mpr (by simpa using e.2)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (by simp)
      right_inv := fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (by simp) }
  have hsrc : ∀ e, (regionGraph (translateRegion v Λ)).src (eEq e) = vEq ((regionGraph Λ).src e) :=
    fun ⟨⟨_, _⟩, _⟩ => Subtype.ext rfl
  have hdst : ∀ e, (regionGraph (translateRegion v Λ)).dst (eEq e) = vEq ((regionGraph Λ).dst e) :=
    fun ⟨⟨u, i⟩, _⟩ => Subtype.ext (by
      funext j; dsimp only [regionGraph, eEq, vEq, stepPos, Pi.add_apply]
      by_cases hj : j = i <;> simp [hj, add_assoc])
  have hconn : ∀ (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (translateRegion v Λ)}) a b,
      (regionGraph (translateRegion v Λ)).connRel freePartition ω (vEq a) (vEq b) ↔
      (regionGraph Λ).connRel freePartition (fun e => ω (eEq e)) a b := fun ω a b => by
    constructor
    · intro h
      have hgen : ∀ u w, (regionGraph (translateRegion v Λ)).connRel freePartition ω u w →
          (regionGraph Λ).connRel freePartition (fun e => ω (eEq e)) (vEq.symm u) (vEq.symm w) := by
        intro u w huw; induction huw with
        | rel x y hxy =>
          rcases hxy with rfl | ⟨e, ho, he⟩
          · exact Relation.EqvGen.refl _
          · refine Relation.EqvGen.rel _ _ (Or.inr ⟨eEq.symm e, by simpa using ho, ?_⟩)
            have hs : (regionGraph Λ).src (eEq.symm e) = vEq.symm ((regionGraph (translateRegion v Λ)).src e) := by
              apply vEq.injective; rw [vEq.apply_symm_apply, ← hsrc (eEq.symm e), eEq.apply_symm_apply]
            have hd' : (regionGraph Λ).dst (eEq.symm e) = vEq.symm ((regionGraph (translateRegion v Λ)).dst e) := by
              apply vEq.injective; rw [vEq.apply_symm_apply, ← hdst (eEq.symm e), eEq.apply_symm_apply]
            rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨hs.trans (congrArg vEq.symm h1), hd'.trans (congrArg vEq.symm h2)⟩
            · exact Or.inr ⟨hs.trans (congrArg vEq.symm h1), hd'.trans (congrArg vEq.symm h2)⟩
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
      simpa using hgen (vEq a) (vEq b) h
    · intro h; induction h with
      | rel x y hxy =>
        rcases hxy with rfl | ⟨e, ho, he⟩
        · exact Relation.EqvGen.refl _
        · refine Relation.EqvGen.rel _ _ (Or.inr ⟨eEq e, ho, ?_⟩)
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨(hsrc e).trans (congrArg vEq h1), (hdst e).trans (congrArg vEq h2)⟩
          · exact Or.inr ⟨(hsrc e).trans (congrArg vEq h1), (hdst e).trans (congrArg vEq h2)⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
  have hwt : ∀ (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (translateRegion v Λ)}),
      (regionGraph (translateRegion v Λ)).fkWeight freePartition p q ω =
      (regionGraph Λ).fkWeight freePartition p q (fun e => ω (eEq e)) := fun ω => by
    unfold FinGraph.fkWeight
    have ho : openCount ω = openCount (fun e => ω (eEq e)) := by
      unfold openCount
      exact Finset.card_bij (fun e _ => eEq.symm e)
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => eEq.symm.injective h)
        (fun e he => ⟨eEq e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, eEq.symm_apply_apply e⟩)
    have hc : closedCount ω = closedCount (fun e => ω (eEq e)) := by
      unfold closedCount
      exact Finset.card_bij (fun e _ => eEq.symm e)
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => eEq.symm.injective h)
        (fun e he => ⟨eEq e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, eEq.symm_apply_apply e⟩)
    have hk : (regionGraph (translateRegion v Λ)).compCount freePartition ω =
        (regionGraph Λ).compCount freePartition (fun e => ω (eEq e)) := by
      unfold FinGraph.compCount
      let qEq : Quotient ((regionGraph Λ).connSetoid freePartition (fun e => ω (eEq e))) ≃
          Quotient ((regionGraph (translateRegion v Λ)).connSetoid freePartition ω) :=
        Quotient.congr vEq (fun a b => (hconn ω a b).symm)
      exact (Fintype.card_congr qEq).symm
    rw [ho, hc, hk]
  have hZ : (regionGraph (translateRegion v Λ)).fkZ freePartition p q =
      (regionGraph Λ).fkZ freePartition p q := by
    unfold FinGraph.fkZ
    exact Finset.sum_bij (fun ω _ => fun e => ω (eEq e)) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => funext fun e => by simpa using congrFun h (eEq.symm e))
      (fun ω _ => ⟨fun e => ω (eEq.symm e), Finset.mem_univ _, funext fun e => by simp⟩)
      (fun ω _ => hwt ω)
  unfold FinGraph.fkEventProb FinGraph.fkProb
  exact Finset.sum_bij (fun ω _ => fun e => ω (eEq e)) (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => funext fun e => by simpa using congrFun h (eEq.symm e))
    (fun ω _ => ⟨fun e => ω (eEq.symm e), Finset.mem_univ _, funext fun e => by simp⟩)
    (fun ω _ => by
      dsimp only
      have hcr : (regionGraph (translateRegion v Λ)).connRel freePartition ω
            ⟨v + x, mem_translateRegion_iff.mpr (by simpa using hx)⟩
            ⟨v + y, mem_translateRegion_iff.mpr (by simpa using hy)⟩ ↔
          (regionGraph Λ).connRel freePartition (fun e => ω (eEq e)) ⟨x, hx⟩ ⟨y, hy⟩ :=
        hconn ω ⟨x, hx⟩ ⟨y, hy⟩
      by_cases h1 : (regionGraph Λ).connRel freePartition (fun e => ω (eEq e)) ⟨x, hx⟩ ⟨y, hy⟩
      · rw [if_pos (hcr.mpr h1), if_pos h1, hwt ω, hZ]
      · rw [if_neg (mt hcr.mp h1), if_neg h1])

/-- **Theorem `main`, Part C1 (Supercritical flow lower bound)**:
For every integer `d ≥ 3`, real `q ≥ 1`, and supercritical `p ∈ (p_c(q,d), 1]`, there exist
a slab thickness `L : ℕ` and a constant `c > 0` such that for all `k ≥ 2 * L + 1` and all
finite horizons `M ≥ k`,
`E^1_{B_M, p, q}[G_k^{(M)}] ≥ c * k^{d - 2}`. -/
theorem flow_lower_bound_C1 {d : ℕ} (hd : 3 ≤ d) {q p : ℝ} (hq : 1 ≤ q)
    (hpc_p : pc d q < p) (hp1 : p ≤ 1) :
    ∃ (L : ℕ) (c : ℝ), 0 < c ∧
      ∀ (k M : ℕ), 2 * L + 1 ≤ k → k ≤ M →
        c * (k : ℝ) ^ (d - 2) ≤
        (regionGraph (Box d M)).fkExpect (wiredPartition (Box d M)) p q
          (fun ω => (maxEdgeDisjointPaths d k M ω : ℝ)) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hphat_lt : phat_c d q < p := (phat_c_eq_pc hd hq).symm ▸ hpc_p
  -- Extract `p₀ ∈ (0, p)` with uniform slab lower bound `c_slab > 0` at thickness `L`.
  have hS_ne : {p' : ℝ | p' ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ L : ℕ, 0 < sInf {r : ℝ | ∃ N : ℕ, 1 ≤ N ∧ ∃ x ∈ Slab d L N,
        r = slabFreeConnProb d L N p' q x}}.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : phat_c d q = 0 := by unfold phat_c; rw [hemp]; simp
    have : (1 : ℝ) ∈ {p' : ℝ | p' ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ L : ℕ, 0 < sInf {r : ℝ | ∃ N : ℕ, 1 ≤ N ∧ ∃ x ∈ Slab d L N,
          r = slabFreeConnProb d L N p' q x}} := by
      refine ⟨⟨zero_le_one, le_rfl⟩, 0, ?_⟩
      -- Reuse `pc_le_phat_c`'s trivial fact: at `p = 1`, `slabFreeConnProb = 1`
      have h1 : ∀ N ≥ 1, ∀ x ∈ Slab d 0 N, (1 : ℝ) ≤ slabFreeConnProb d 0 N 1 q x := by
        intro N _ x hx
        unfold slabFreeConnProb; rw [dif_pos hx]
        have hconn1 : (regionGraph (Slab d 0 N)).connRel freePartition (fun _ => true)
            ⟨0, zero_mem_Slab d 0 N⟩ ⟨x, hx⟩ := by
          have hstep : ∀ (y : Site d) (i : Fin d) (hy : y ∈ Slab d 0 N) (hz : stepPos y i ∈ Slab d 0 N),
              (regionGraph (Slab d 0 N)).connRel freePartition (fun _ => true) ⟨y, hy⟩ ⟨stepPos y i, hz⟩ :=
            fun y i hy hz => Relation.EqvGen.rel _ _
              (Or.inr ⟨⟨(y, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩, hz⟩⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩)
          have hwalk : ∀ (n : ℕ) (y : Site d) (i : Fin d) (hy : y ∈ Slab d 0 N)
              (hseg : ∀ j : ℕ, j ≤ n → Function.update y i (y i + (j : ℤ)) ∈ Slab d 0 N),
              (regionGraph (Slab d 0 N)).connRel freePartition (fun _ => true) ⟨y, hy⟩
                ⟨Function.update y i (y i + (n : ℤ)), hseg n le_rfl⟩ := by
            intro n; induction n with
            | zero =>
              intro y i hy hseg
              have : Function.update y i (y i + ((0 : ℕ) : ℤ)) = y := by funext j; by_cases h : j = i <;> simp [h]
              rw [show (⟨Function.update y i (y i + ((0 : ℕ) : ℤ)), hseg 0 le_rfl⟩ : {z // z ∈ Slab d 0 N}) = ⟨y, hy⟩ from Subtype.ext this]
              exact Relation.EqvGen.refl _
            | succ n ih =>
              intro y i hy hseg
              have hn := hseg n (Nat.le_succ n)
              have hstep_eq : stepPos (Function.update y i (y i + (n : ℤ))) i =
                  Function.update y i (y i + ((n + 1 : ℕ) : ℤ)) := by
                funext j; dsimp only [stepPos]; by_cases hj : j = i; subst hj; simp; ring; simp [hj]
              have h1 := ih y i hy (fun j hj => hseg j (Nat.le_succ_of_le hj))
              have h2 := hstep _ i hn (hstep_eq ▸ hseg (n + 1) le_rfl)
              rw [show (⟨stepPos (Function.update y i (y i + (n : ℤ))) i, hstep_eq ▸ hseg (n + 1) le_rfl⟩ : {z // z ∈ Slab d 0 N}) =
                ⟨Function.update y i (y i + ((n + 1 : ℕ) : ℤ)), hseg (n + 1) le_rfl⟩ from Subtype.ext hstep_eq] at h2
              exact Relation.EqvGen.trans _ _ _ h1 h2
          have haxis : ∀ (y : Site d) (i : Fin d) (hy : y ∈ Slab d 0 N) (t : ℤ)
              (hseg : ∀ s : ℤ, min (y i) t ≤ s → s ≤ max (y i) t → Function.update y i s ∈ Slab d 0 N),
              (regionGraph (Slab d 0 N)).connRel freePartition (fun _ => true) ⟨y, hy⟩
                ⟨Function.update y i t, hseg t (min_le_right _ _) (le_max_right _ _)⟩ := by
            intro y i hy t hseg
            by_cases hle : y i ≤ t
            · have heq : y i + ((t - y i).toNat : ℤ) = t := by omega
              have h := hwalk (t - y i).toNat y i hy (fun j hj => hseg _ (by omega) (by omega))
              rw [show (⟨Function.update y i (y i + ((t - y i).toNat : ℤ)), hseg _ (by omega) (by omega)⟩ :
                  {z // z ∈ Slab d 0 N}) = ⟨Function.update y i t, hseg t (min_le_right _ _) (le_max_right _ _)⟩ from
                Subtype.ext (congrArg (Function.update y i) heq)] at h
              exact h
            · push Not at hle
              have ht := hseg t (min_le_right _ _) (le_max_right _ _)
              have heq : t + ((y i - t).toNat : ℤ) = y i := by omega
              have heq_y : Function.update (Function.update y i t) i (Function.update y i t i + ((y i - t).toNat : ℤ)) = y := by
                funext j; by_cases hj : j = i; subst hj; simp; omega; simp [hj]
              have h := hwalk (y i - t).toNat (Function.update y i t) i ht (fun j hj => by
                have hupd : Function.update (Function.update y i t) i (Function.update y i t i + (j : ℤ)) =
                    Function.update y i (t + (j : ℤ)) := by funext k; by_cases hk : k = i <;> simp [hk]
                rw [hupd]; exact hseg _ (by omega) (by omega))
              rw [show (⟨Function.update (Function.update y i t) i (Function.update y i t i + ((y i - t).toNat : ℤ)), _⟩ :
                  {z // z ∈ Slab d 0 N}) = ⟨y, hy⟩ from Subtype.ext heq_y] at h
              exact Relation.EqvGen.symm _ _ h
          have hx_c : ∀ i : Fin d, if i.val < d - 2 then x i = 0 else -(N : ℤ) ≤ x i ∧ x i ≤ (N : ℤ) := by
            intro i; rcases mem_Slab_iff.mp hx with ⟨h1, h2⟩
            by_cases hi : i.val < d - 2
            · simp only [hi, ite_true]; have := h1 i hi; omega
            · simp only [hi, ite_false]; exact h2 i (by omega)
          let i1 : Fin d := ⟨d - 2, by omega⟩
          let i2 : Fin d := ⟨d - 1, by omega⟩
          let y1 : Site d := Function.update (0 : Site d) i1 (x i1)
          have hseg1 : ∀ s : ℤ, min ((0 : Site d) i1) (x i1) ≤ s → s ≤ max ((0 : Site d) i1) (x i1) →
              Function.update (0 : Site d) i1 s ∈ Slab d 0 N := fun s h1 h2 => by
            rw [mem_Slab_iff]; refine ⟨fun i hi => ?_, fun i hi => ?_⟩
            · have hne : i ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i1] at this; omega
              simp [Function.update_of_ne hne]
            · by_cases hEq : i = i1
              · rw [hEq]; have hxi := hx_c i1; simp only [i1, show ¬ (d - 2 < d - 2) by omega, ite_false] at hxi ⊢
                simp only [Function.update_self, Pi.zero_apply] at h1 h2 ⊢
                have hlo : -(N : ℤ) ≤ x i1 := hxi.1
                have hhi : x i1 ≤ (N : ℤ) := hxi.2
                rcases le_total (0 : ℤ) (x i1) with h0 | h0
                · rw [min_eq_left h0] at h1; rw [max_eq_right h0] at h2; exact ⟨by linarith, by linarith⟩
                · rw [min_eq_right h0] at h1; rw [max_eq_left h0] at h2; exact ⟨by linarith, by linarith⟩
              · simp [Function.update_of_ne hEq]
          have hseg2 : ∀ s : ℤ, min (y1 i2) (x i2) ≤ s → s ≤ max (y1 i2) (x i2) →
              Function.update y1 i2 s ∈ Slab d 0 N := fun s h1 h2 => by
            rw [mem_Slab_iff]; refine ⟨fun i hi => ?_, fun i hi => ?_⟩
            · have hne2 : i ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i2] at this; omega
              have hne1 : i ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i1] at this; omega
              simp [Function.update_of_ne hne2, y1, Function.update_of_ne hne1]
            · by_cases hi2 : i = i2
              · rw [hi2]; have hxi := hx_c i2; simp only [i2, show ¬ (d - 1 < d - 2) by omega, ite_false] at hxi ⊢
                have hy1i2 : y1 i2 = 0 := by dsimp only [y1]; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega)]; rfl
                simp only [Function.update_self, hy1i2] at h1 h2 ⊢
                have hlo : -(N : ℤ) ≤ x i2 := hxi.1
                have hhi : x i2 ≤ (N : ℤ) := hxi.2
                rcases le_total (0 : ℤ) (x i2) with h0 | h0
                · rw [min_eq_left h0] at h1; rw [max_eq_right h0] at h2; exact ⟨by linarith, by linarith⟩
                · rw [min_eq_right h0] at h1; rw [max_eq_left h0] at h2; exact ⟨by linarith, by linarith⟩
              · by_cases hi1 : i = i1
                · rw [hi1]; have := hx_c i1; simp only [i1, show ¬ (d - 2 < d - 2) by omega, ite_false] at this ⊢
                  rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega)]
                  dsimp only [y1]; rw [Function.update_self]; exact this
                · simp [Function.update_of_ne hi2, y1, Function.update_of_ne hi1]
          have h1 := haxis 0 i1 (zero_mem_Slab d 0 N) (x i1) hseg1
          have h2 := haxis y1 i2 (hseg1 (x i1) (min_le_right _ _) (le_max_right _ _)) (x i2) hseg2
          have hx_eq : Function.update y1 i2 (x i2) = x := by
            funext i
            by_cases hi2 : i = i2; subst hi2; simp
            by_cases hi1 : i = i1; subst hi1; simp [y1, hi2]
            have hlt : i.val < d - 2 := by
              have hne1 : i.val ≠ d - 2 := fun h => hi1 (Fin.ext h)
              have hne2 : i.val ≠ d - 1 := fun h => hi2 (Fin.ext h)
              omega
            have := hx_c i; simp only [hlt, ite_true] at this
            simp [y1, hi1, hi2, this]
          rw [show (⟨Function.update y1 i2 (x i2), _⟩ : {z // z ∈ Slab d 0 N}) = ⟨x, hx⟩ from Subtype.ext hx_eq] at h2
          exact Relation.EqvGen.trans _ _ _ h1 h2
        have hsum1 := (regionGraph (Slab d 0 N)).sum_fkProb_eq_one freePartition zero_le_one le_rfl hq0
        have hw0 : ∀ ω, ω ≠ (fun _ => true) → (regionGraph (Slab d 0 N)).fkProb freePartition 1 q ω = 0 := fun ω hne => by
          unfold FinGraph.fkProb FinGraph.fkWeight
          have hex : ∃ e, ω e = false := by
            by_contra hall; push Not at hall; exact hne (funext fun e => by cases h : ω e <;> simp_all)
          obtain ⟨e, he⟩ := hex
          have hpos : 0 < closedCount ω := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
          simp [zero_pow hpos.ne']
        have hp1_eq : (regionGraph (Slab d 0 N)).fkProb freePartition 1 q (fun _ => true) = 1 := by
          have : ∑ ω, (regionGraph (Slab d 0 N)).fkProb freePartition 1 q ω =
              (regionGraph (Slab d 0 N)).fkProb freePartition 1 q (fun _ => true) :=
            Finset.sum_eq_single (fun _ => true) (fun ω _ hne => hw0 ω hne) (by simp)
          linarith
        unfold FinGraph.fkEventProb
        have : ∑ ω, (if (regionGraph (Slab d 0 N)).connRel freePartition ω ⟨0, zero_mem_Slab d 0 N⟩ ⟨x, hx⟩
            then (regionGraph (Slab d 0 N)).fkProb freePartition 1 q ω else 0) =
            (regionGraph (Slab d 0 N)).fkProb freePartition 1 q (fun _ => true) :=
          Finset.sum_eq_single (fun _ => true) (fun ω _ hne => by rw [hw0 ω hne, ite_self]) (by simp)
            |>.trans (if_pos hconn1)
        linarith
      exact lt_of_lt_of_le one_pos (le_csInf
        ⟨slabFreeConnProb d 0 1 1 q 0, 1, le_rfl, 0, zero_mem_Slab d 0 1, rfl⟩
        fun _ ⟨N, hN, x, hx, hEq⟩ => hEq ▸ h1 N hN x hx)
    rw [hemp] at this; exact this
  obtain ⟨p₀, hp₀_mem, hp₀_lt⟩ := exists_lt_of_csInf_lt hS_ne hphat_lt
  obtain ⟨⟨hp₀0, hp₀1⟩, L, hc_inf⟩ := hp₀_mem
  let c_slab : ℝ := sInf {r : ℝ | ∃ N : ℕ, 1 ≤ N ∧ ∃ x ∈ Slab d L N, r = slabFreeConnProb d L N p₀ q x}
  have hc_slab_le : ∀ (N : ℕ), 1 ≤ N → ∀ x ∈ Slab d L N, c_slab ≤ slabFreeConnProb d L N p q x := by
    intro N hN x hx
    have h1 : c_slab ≤ slabFreeConnProb d L N p₀ q x :=
      csInf_le ⟨0, fun _ ⟨_, _, _, _, hEq⟩ => hEq ▸ by
        unfold slabFreeConnProb; split_ifs with h
        · exact fkEventProb_nonneg _ _ hp₀0 hp₀1 hq0 _⟩ ⟨N, hN, x, hx, rfl⟩
    refine h1.trans ?_
    unfold slabFreeConnProb; rw [dite_eq_left hx, dite_eq_left hx]
    exact (regionGraph (Slab d L N)).fkEventProb_mono_param le_rfl hp₀0 hp₀_lt.le hp1 hq
      fun _ _ hle hcr => connRel_mono_cfg _ freePartition hle hcr
  let c : ℝ := c_slab / ((2 * (2 * L + 1 : ℕ) : ℕ) : ℝ) ^ (d - 2)
  refine ⟨L, c, by dsimp only [c]; positivity, fun k M hkL hkM => ?_⟩
  let step : ℕ := 2 * L + 1
  let r : ℕ := (k - L) / step
  let idxSet : Finset (Site d) :=
    Fintype.piFinset fun i : Fin d =>
      if i.val < d - 2 then Finset.Icc (-(r : ℤ)) (r : ℤ) else {0}
  let mkOrigin (t : Site d) : Site d := fun i => t i * (step : ℤ)
  have hmk_inj : Function.Injective mkOrigin := fun t₁ t₂ h => by
    funext i; have := congrFun h i; dsimp only [mkOrigin] at this
    exact mul_right_cancel₀ (by dsimp [step]; positivity : (step : ℤ) ≠ 0) this
  let pack : Finset (Site d) := idxSet.image mkOrigin
  have hpack_card : pack.card = (2 * r + 1) ^ (d - 2) := by
    rw [Finset.card_image_of_injective _ hmk_inj, Fintype.card_piFinset]
    have hIcc : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
      rw [Int.card_Icc]; omega
    have hprod : (∏ i : Fin d, (if i.val < d - 2 then Finset.Icc (-(r : ℤ)) (r : ℤ) else {0}).card) =
        ∏ i : Fin d, if i.val < d - 2 then 2 * r + 1 else 1 :=
      Finset.prod_congr rfl fun i _ => by split_ifs <;> simp [hIcc]
    rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    have : (Finset.univ.filter fun i : Fin d => i.val < d - 2).card = d - 2 := by
      have hcard_fin : (Finset.univ : Finset (Fin (d - 2))).card = d - 2 := Fintype.card_fin (d - 2)
      conv_rhs => rw [← hcard_fin]
      exact Finset.card_bij
        (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (d - 2)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (fun z : Fin (d - 2) => z.val) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
    exact this
  -- Every `v ∈ pack` satisfies `v ∈ Box d k`, `translateRegion v (Slab d L M) ⊆ Box d M`,
  -- and distinct `v₁, v₂ ∈ pack` yield pairwise vertex-disjoint slab translates.
  have hM_pos : 1 ≤ M := by omega
  let eLast : Site d := Function.update (0 : Site d) ⟨d - 1, by omega⟩ (M : ℤ)
  have heLast_mem : eLast ∈ Slab d L M := by
    rw [mem_Slab_iff]; refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hne : i ≠ ⟨d - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [eLast, Function.update_of_ne hne]
    · by_cases hEq : i = ⟨d - 1, by omega⟩
      · rw [hEq]; simp [eLast]
      · simp [eLast, Function.update_of_ne hEq]
  have hv_in_k : ∀ v ∈ pack, v ∈ Box d k := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
    rw [mem_Box_iff]; intro i
    have hti := Fintype.mem_piFinset.mp ht i
    dsimp only [mkOrigin]
    by_cases hi : i.val < d - 2
    · simp only [hi, ite_true, Finset.mem_Icc] at hti
      have hrm : (r : ℤ) * (step : ℤ) ≤ (k : ℤ) - (L : ℤ) := by
        have hnat : r * step ≤ k - L := Nat.div_mul_le_self (k - L) step
        have h1 : (r : ℤ) * (step : ℤ) ≤ ((k - L : ℕ) : ℤ) := by exact_mod_cast hnat
        rwa [Nat.cast_sub (by omega : L ≤ k)] at h1
      have hL0 : (0 : ℤ) ≤ (L : ℤ) := Nat.cast_nonneg L
      have hs0 : (0 : ℤ) ≤ (step : ℤ) := Nat.cast_nonneg step
      constructor <;> nlinarith
    · simp only [hi, ite_false, Finset.mem_singleton] at hti
      simp [hti]
  have hsub_M : ∀ v ∈ pack, translateRegion v (Slab d L M) ⊆ Box d M := fun v hv x hx => by
    rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rw [mem_Box_iff]; intro i
    have hti := Fintype.mem_piFinset.mp ht i
    rcases mem_Slab_iff.mp hy with ⟨hy1, hy2⟩
    dsimp only [mkOrigin, Pi.add_apply]
    by_cases hi : i.val < d - 2
    · simp only [hi, ite_true, Finset.mem_Icc] at hti
      have hyi := hy1 i hi
      have hrm : (r : ℤ) * (step : ℤ) ≤ (k : ℤ) - (L : ℤ) := by
        have hnat : r * step ≤ k - L := Nat.div_mul_le_self (k - L) step
        have h1 : (r : ℤ) * (step : ℤ) ≤ ((k - L : ℕ) : ℤ) := by exact_mod_cast hnat
        rwa [Nat.cast_sub (by omega : L ≤ k)] at h1
      have hs0 : (0 : ℤ) ≤ (step : ℤ) := Nat.cast_nonneg step
      have hkM' : (k : ℤ) ≤ (M : ℤ) := Nat.cast_le.mpr hkM
      constructor <;> nlinarith
    · simp only [hi, ite_false, Finset.mem_singleton] at hti
      have hyi := hy2 i (by omega)
      simp only [hti, zero_mul, zero_add]; exact hyi
  have hdisj : ∀ v₁ ∈ pack, ∀ v₂ ∈ pack, v₁ ≠ v₂ →
      Disjoint (translateRegion v₁ (Slab d L M)) (translateRegion v₂ (Slab d L M)) := by
    intro v₁ h1 v₂ h2 hne
    rcases Finset.mem_image.mp h1 with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨t₂, ht₂, rfl⟩
    have htne : t₁ ≠ t₂ := fun h => hne (congrArg mkOrigin h)
    have ⟨i, hi_ne⟩ : ∃ i, t₁ i ≠ t₂ i := by
      by_contra hall; push Not at hall; exact htne (funext hall)
    have hi_lt : i.val < d - 2 := by
      by_contra hge
      have a1 := Fintype.mem_piFinset.mp ht₁ i
      have a2 := Fintype.mem_piFinset.mp ht₂ i
      simp only [hge, ite_false, Finset.mem_singleton] at a1 a2
      exact hi_ne (a1.trans a2.symm)
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    rcases Finset.mem_image.mp hx₁ with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨y₂, hy₂, hEq⟩
    have h1i := (mem_Slab_iff.mp hy₁).1 i hi_lt
    have h2i := (mem_Slab_iff.mp hy₂).1 i hi_lt
    have hci := congrFun hEq i; dsimp only [mkOrigin, Pi.add_apply] at hci
    have hgap : (step : ℤ) ≤ |(t₁ i - t₂ i) * (step : ℤ)| := by
      have : 1 ≤ |t₁ i - t₂ i| := Int.one_le_abs (sub_ne_zero.mpr hi_ne)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) step)]
      nlinarith
    have hdiff : (t₁ i - t₂ i) * (step : ℤ) = y₂ i - y₁ i := by linarith
    rw [hdiff] at hgap
    dsimp only [step] at hgap
    have h_abs : |y₂ i - y₁ i| ≤ 2 * (L : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    omega
  -- Event `A_v ω`: `v` connects to `v + eLast` inside `translateRegion v (Slab d L M)`.
  let A_v (v : Site d) (hv : v ∈ pack) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d M)}) : Prop :=
    (regionGraph (translateRegion v (Slab d L M))).connRel freePartition
      (restrictCfg (hsub_M v hv) ω)
      ⟨v + 0, mem_translateRegion_iff.mpr (by simpa using zero_mem_Slab d L M)⟩
      ⟨v + eLast, mem_translateRegion_iff.mpr (by simpa using heLast_mem)⟩
  -- Pointwise bound: number of open slab crossings ≤ `maxEdgeDisjointPaths d k M ω`.
  have hpt : ∀ ω, ((pack.attach.filter fun v => @Decidable.decide (A_v v.1 v.2 ω) (Classical.propDecidable _) = true).card : ℝ) ≤
      (maxEdgeDisjointPaths d k M ω : ℝ) := fun ω => by
    have hnat : (pack.attach.filter fun v => @Decidable.decide (A_v v.1 v.2 ω) (Classical.propDecidable _) = true).card ≤
        maxEdgeDisjointPaths d k M ω := by
      let S := pack.attach.filter fun v => @Decidable.decide (A_v v.1 v.2 ω) (Classical.propDecidable _) = true
      have hwalk_of : ∀ v ∈ S, ∃ γ : List {e : LatticeEdge d // e ∈ inducedEdges (Box d M)},
          isCrossingPath d k M ω γ ∧ ∀ e ∈ γ, e.1 ∈ inducedEdges (translateRegion v.1 (Slab d L M)) := by
        intro v hv
        have hAv : A_v v.1 v.2 ω := @of_decide_eq_true _ (Classical.propDecidable _) (Finset.mem_filter.mp hv).2
        obtain ⟨γ₀, hγ₀⟩ := connRel_exists_openWalk _ _ hAv
        let γ := γ₀.map fun e => (⟨e.1, inducedEdges_mono (hsub_M v.1 v.2) e.2⟩ : {e : LatticeEdge d // e ∈ inducedEdges (Box d M)})
        have hγ := hγ₀.map_sub (hsub_M v.1 v.2)
        have hne_end : (⟨v.1 + 0, hsub_M v.1 v.2 (mem_translateRegion_iff.mpr (by simpa using zero_mem_Slab d L M))⟩ :
            {x : Site d // x ∈ Box d M}) ≠ ⟨v.1 + eLast, hsub_M v.1 v.2 (mem_translateRegion_iff.mpr (by simpa using heLast_mem))⟩ := by
          intro hEq; have := congrFun (congrArg Subtype.val hEq) ⟨d - 1, by omega⟩
          simp only [Pi.add_apply, Pi.zero_apply, add_zero, eLast, Function.update_self] at this
          have hM0 : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
          linarith
        have hbdy : v.1 + eLast ∈ innerBoundary (Box d M) := by
          refine mem_innerBoundary_Box_iff.mpr ⟨hsub_M v.1 v.2 (mem_translateRegion_iff.mpr (by simpa using heLast_mem)),
            ⟨d - 1, by omega⟩, Or.inl ?_⟩
          rcases Finset.mem_image.mp v.2 with ⟨t, ht, hvt⟩
          have hti := Fintype.mem_piFinset.mp ht ⟨d - 1, by omega⟩
          simp only [show ¬ (d - 1 < d - 2) by omega, ite_false, Finset.mem_singleton] at hti
          simp [← hvt, mkOrigin, hti, eLast]
        exact ⟨γ, ⟨hγ.nonempty_of_ne hne_end, _, _, by simpa using hv_in_k v.1 v.2, hbdy, hγ⟩,
          fun e he => by rcases List.mem_map.mp he with ⟨e₀, _, rfl⟩; exact e₀.2⟩
      choose f hf_path hf_in using hwalk_of
      let P : Finset (List {e : LatticeEdge d // e ∈ inducedEdges (Box d M)}) :=
        S.attach.image fun v => f v.1 v.2
      have hdisj_e : ∀ v₁ v₂ (h1 : v₁ ∈ S) (h2 : v₂ ∈ S), v₁ ≠ v₂ →
          ∀ e, e ∈ f v₁ h1 → e ∉ f v₂ h2 := by
        intro v₁ v₂ h1 h2 hne e he1 he2
        have hm1 := hf_in v₁ h1 e he1
        have hm2 := hf_in v₂ h2 e he2
        have hv1 := (Finset.mem_product.mp (Finset.mem_filter.mp hm1).1).1
        have hv2 := (Finset.mem_product.mp (Finset.mem_filter.mp hm2).1).1
        exact Finset.disjoint_left.mp (hdisj v₁.1 v₁.2 v₂.1 v₂.2 (fun h => hne (Subtype.ext h))) hv1 hv2
      have hinj : Set.InjOn (fun v : {x // x ∈ S} => f v.1 v.2) ↑S.attach := by
        intro v₁ _ v₂ _ hEq
        by_contra hne
        have hvne : v₁.1 ≠ v₂.1 := fun h => hne (Subtype.ext h)
        cases h : f v₁.1 v₁.2 with
        | nil => exact (hf_path v₁.1 v₁.2).1 h
        | cons e _ =>
          have he1 : e ∈ f v₁.1 v₁.2 := by rw [h]; exact List.mem_cons_self
          have he2 : e ∈ f v₂.1 v₂.2 := by dsimp only at hEq; rwa [← hEq]
          exact hdisj_e v₁.1 v₂.1 v₁.2 v₂.2 hvne e he1 he2
      have hP_card : P.card = S.card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
      have hmem : S.card ∈ {m : ℕ | ∃ P : Finset (List {e : LatticeEdge d // e ∈ inducedEdges (Box d M)}),
          P.card = m ∧ (∀ γ ∈ P, isCrossingPath d k M ω γ) ∧
          (∀ γ₁ ∈ P, ∀ γ₂ ∈ P, γ₁ ≠ γ₂ → ∀ e, e ∈ γ₁ → e ∉ γ₂)} :=
        ⟨P, hP_card,
          fun γ hγ => by rcases Finset.mem_image.mp hγ with ⟨v, _, rfl⟩; exact hf_path v.1 v.2,
          fun γ₁ h₁ γ₂ h₂ hne e he1 he2 => by
            rcases Finset.mem_image.mp h₁ with ⟨v₁, _, rfl⟩
            rcases Finset.mem_image.mp h₂ with ⟨v₂, _, rfl⟩
            have hvne : v₁.1 ≠ v₂.1 := fun h => hne (by have : v₁ = v₂ := Subtype.ext h; subst this; rfl)
            exact hdisj_e v₁.1 v₂.1 v₁.2 v₂.2 hvne e he1 he2⟩
      have hbdd : BddAbove {m : ℕ | ∃ P : Finset (List {e : LatticeEdge d // e ∈ inducedEdges (Box d M)}),
          P.card = m ∧ (∀ γ ∈ P, isCrossingPath d k M ω γ) ∧
          (∀ γ₁ ∈ P, ∀ γ₂ ∈ P, γ₁ ≠ γ₂ → ∀ e, e ∈ γ₁ → e ∉ γ₂)} := by
        refine ⟨(inducedEdges (Box d M)).card, ?_⟩
        rintro m ⟨P', rfl, hcr', hdj'⟩
        have hpick : ∀ γ ∈ P', ∃ e, e ∈ γ := fun γ hγ => by
          cases h : γ with
          | nil => exact ((hcr' γ hγ).1 h).elim
          | cons e _ => exact ⟨e, List.mem_cons_self⟩
        choose g hg using hpick
        refine (Finset.card_attach (s := P')).symm.le.trans (Finset.card_le_card_of_injOn (fun γ => (g γ.1 γ.2).1)
          (fun γ _ => (g γ.1 γ.2).2)
          (fun γ₁ _ γ₂ _ hEq => by
            by_contra hne
            have h1 := hg γ₁.1 γ₁.2
            have h2 := hg γ₂.1 γ₂.2
            have : g γ₁.1 γ₁.2 = g γ₂.1 γ₂.2 := Subtype.ext hEq
            exact hdj' γ₁.1 γ₁.2 γ₂.1 γ₂.2 (fun h => hne (Subtype.ext h)) _ h1 (this ▸ h2)))
      exact le_csSup hbdd hmem
    exact_mod_cast hnat
  -- Take expectation, apply `region_free_le_region` + translation invariance + packing lower bound.
  have hlin : (∑ v ∈ pack.attach, (regionGraph (Box d M)).fkEventProb (wiredPartition (Box d M)) p q (A_v v.1 v.2)) ≤
      (regionGraph (Box d M)).fkExpect (wiredPartition (Box d M)) p q (fun ω => (maxEdgeDisjointPaths d k M ω : ℝ)) := by
    calc _ = (regionGraph (Box d M)).fkExpect (wiredPartition (Box d M)) p q
              (fun ω => ((pack.attach.filter fun v => @Decidable.decide (A_v v.1 v.2 ω) (Classical.propDecidable _) = true).card : ℝ)) := by
            unfold FinGraph.fkEventProb FinGraph.fkExpect
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ω _ => ?_
            have hcard : ((pack.attach.filter fun v => @Decidable.decide (A_v v.1 v.2 ω) (Classical.propDecidable _) = true).card : ℝ) =
                ∑ v ∈ pack.attach, if A_v v.1 v.2 ω then (1 : ℝ) else 0 := by
              simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
                decide_eq_true_eq]
            dsimp only; rw [hcard, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      _ ≤ _ := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω)
            ((regionGraph (Box d M)).fkProb_nonneg _ (by linarith : 0 ≤ p) hp1 hq0 ω)
  have hterm : ∀ v : {x // x ∈ pack}, c_slab ≤
      (regionGraph (Box d M)).fkEventProb (wiredPartition (Box d M)) p q (A_v v.1 v.2) := fun v => by
    have h1 := hc_slab_le M hM_pos eLast heLast_mem
    unfold slabFreeConnProb at h1; rw [dite_eq_left heLast_mem] at h1
    have h2 := (translateRegion_free_conn_eq v.1 (Slab d L M) p q (zero_mem_Slab d L M) heLast_mem).symm
    have h3 := region_free_le_region (hsub_M v.1 v.2) (wiredPartition (Box d M))
      (by linarith : 0 ≤ p) hp1 hq
      (fun ω => (regionGraph (translateRegion v.1 (Slab d L M))).connRel freePartition ω
        ⟨v.1 + 0, Finset.mem_image.mpr ⟨0, zero_mem_Slab d L M, rfl⟩⟩
        ⟨v.1 + eLast, Finset.mem_image.mpr ⟨eLast, heLast_mem, rfl⟩⟩)
      (fun _ _ hle hcr => connRel_mono_cfg _ freePartition hle hcr)
    exact h1.trans (h2.trans_le h3)
  have hsum_lb : (pack.card : ℝ) * c_slab ≤
      (regionGraph (Box d M)).fkExpect (wiredPartition (Box d M)) p q (fun ω => (maxEdgeDisjointPaths d k M ω : ℝ)) := by
    calc (pack.card : ℝ) * c_slab = ∑ _v ∈ pack.attach, c_slab := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ ≤ ∑ v ∈ pack.attach, (regionGraph (Box d M)).fkEventProb (wiredPartition (Box d M)) p q (A_v v.1 v.2) :=
            Finset.sum_le_sum fun v _ => hterm v
      _ ≤ _ := hlin
  have hpack_lb : (k : ℝ) / ((2 * step : ℕ) : ℝ) ≤ (2 * r + 1 : ℝ) := by
    have h1 : k - L ≤ (r + 1) * step := by
      have hda := Nat.div_add_mod (k - L) step
      have hm := Nat.mod_lt (k - L) (by dsimp only [step]; omega : 0 < step)
      dsimp only [r] at *; nlinarith
    have h2 : k ≤ 2 * (k - L) := by omega
    have h3 : k ≤ (2 * r + 1) * (2 * step) := by
      have : r + 1 ≤ 2 * r + 1 := by omega
      nlinarith
    rw [div_le_iff₀ (by dsimp only [step]; positivity)]
    exact_mod_cast h3
  have hpow_lb : (k : ℝ) ^ (d - 2) / (((2 * step : ℕ) : ℝ) ^ (d - 2)) ≤ (pack.card : ℝ) := by
    rw [hpack_card]; push_cast
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) (by push_cast at hpack_lb ⊢; exact hpack_lb) (d - 2)
  calc c * (k : ℝ) ^ (d - 2)
      = ((k : ℝ) ^ (d - 2) / (((2 * step : ℕ) : ℝ) ^ (d - 2))) * c_slab := by dsimp only [c, step]; ring
    _ ≤ (pack.card : ℝ) * c_slab := mul_le_mul_of_nonneg_right hpow_lb (by linarith)
    _ ≤ _ := hsum_lb

end FkSlab
