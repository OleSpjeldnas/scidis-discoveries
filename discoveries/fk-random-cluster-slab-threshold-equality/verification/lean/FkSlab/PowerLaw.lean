import FkSlab.TorusLocal

/-!
# Power-Law Decay of Finite-Volume Disconnection Probability (`PowerLaw.lean`)

Formalizes the third part of §2 Lemma `local` of `notes/proof.tex`:
- `torus_inc_event_le_wired`: any increasing event `A` supported on `B_R` satisfies
  `φ_{𝕋_L}(A) ≤ φ^1_{B_R}(A)` for all `R ≤ L`.
- `wiredBoxArmProb d k M p q` and `hBox d k M p q := 1 - wiredBoxArmProb d k M p q`.
- `hBox_mono_M`, `hBox_anti_k`, `hBox_anti_p`, `hBox_continuousOn`.
- `hBox_step_ineq`: for `k ≥ k₀`, `M ≥ 4 * k`, `t ∈ [p_a, p_b]`,
  `hBox d k M t q ≥ c_step * Real.log k * ∫ s in t..p_b, hBox d (2 * k) (M / 2) s q`.
- `fk_power_law_h`: for any `[p_a, p_b] ⊂ (pc d q, 1)` (`p_a < p_b`, `d ≥ 1`, `q ≥ 1`),
  there exist `C_h > 0`, `c_h > 0` such that for all `k ≥ 1` and all `N_ext ≥ k`,
  `hBox d k N_ext p_b q ≤ C_h * (k : ℝ) ^ (-c_h)`.
-/

namespace FkSlab

open scoped BigOperators
open FinGraph MeasureTheory

/-! ### 1. General Increasing-Event Comparison: Torus ≤ Wired Box -/

/-- Generalization of `torus_edge_le_wired` to any increasing event `A` supported on
`inducedEdges (Box d R)` (`R ≤ L`, `d ≥ 1`):
`φ_{𝕋_L, p, q}(A ∘ torusRestrictBox hRL) ≤ φ^1_{B_R, p, q}(A)`. -/
theorem torus_inc_event_le_wired {d R L : ℕ} (hd : 0 < d) (hRL : R ≤ L)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (A : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R)} → Prop)
    (hA_inc : ∀ ω₁ ω₂, ω₁ ≤ ω₂ → A ω₁ → A ω₂) :
    (torusGraph d L).fkEventProb freePartition p q (fun ω => A (torusRestrictBox hRL ω)) ≤
    (regionGraph (Box d R)).fkEventProb (wiredPartition (Box d R)) p q A := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let E₀ := torusBoxEdges (d := d) hRL
  let eMap := torusBoxEdgeEquiv (d := d) hRL
  let G := torusGraph d L
  let G₀ := subEdgeGraph G E₀
  let imgV : Finset (TorusSite d L) := Finset.univ.image (boxToTorus (d := d) hRL)
  let bdyImg : Finset (TorusSite d L) :=
    (Finset.univ.filter fun x : {x : Site d // x ∈ Box d R} => x.1 ∈ innerBoundary (Box d R)).image
      (boxToTorus (d := d) hRL)
  have hstep_bdy : ∀ (f : TorusSite d L × Fin d), f ∉ E₀ →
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
      have hdst_eq : G.dst (edgeToTorus hRL ⟨(x', i), he_in⟩) = G.dst (u, i) := by
        have hp' := (edgeToTorus_endpoints hRL ⟨(x', i), he_in⟩).2
        rw [hp', ← hy]; congr 1; exact Subtype.ext hstep_eq
      have hu_eq : boxToTorus hRL ⟨x', hx'B⟩ = u := by
        funext j; apply Fin.ext
        have hj_dst := congrArg Fin.val (congrFun hdst_eq j)
        change ((Function.update (boxToTorus hRL ⟨x', hx'B⟩) i
          ⟨(↑(boxToTorus hRL ⟨x', hx'B⟩ i) + 1) % (2 * L + 1), _⟩ j).val) =
          ((Function.update u i ⟨(↑(u i) + 1) % (2 * L + 1), _⟩ j).val) at hj_dst
        by_cases hj : j = i
        · subst hj; rw [Function.update_self, Function.update_self] at hj_dst
          dsimp only at hj_dst
          set a := (boxToTorus hRL ⟨x', hx'B⟩ j).val
          set b := (u j).val
          have ha : a < 2 * L + 1 := (boxToTorus hRL ⟨x', hx'B⟩ j).isLt
          have hb : b < 2 * L + 1 := (u j).isLt
          by_cases h1 : a + 1 < 2 * L + 1 <;> by_cases h2 : b + 1 < 2 * L + 1
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hj_dst; omega
          · rw [Nat.mod_eq_of_lt h1, show b + 1 = 2 * L + 1 by omega, Nat.mod_self] at hj_dst; omega
          · rw [show a + 1 = 2 * L + 1 by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hj_dst; omega
          · omega
        · rw [Function.update_of_ne hj, Function.update_of_ne hj] at hj_dst; exact hj_dst
      exact hf_out (Finset.mem_image.mpr ⟨⟨(x', i), he_in⟩, Finset.mem_univ _, Prod.ext hu_eq rfl⟩)
  let outOrBdy (a : TorusSite d L) : Prop := a ∉ imgV ∨ a ∈ bdyImg
  let ξ_top : Setoid (TorusSite d L) :=
    { r := fun a b => a = b ∨ (outOrBdy a ∧ outOrBdy b)
      iseqv := ⟨fun _ => Or.inl rfl,
        fun h => by rcases h with rfl | ⟨ha, hb⟩; exact Or.inl rfl; exact Or.inr ⟨hb, ha⟩,
        fun h1 h2 => by
          rcases h1 with rfl | ⟨ha, _⟩
          · exact h2
          · rcases h2 with rfl | ⟨_, hc⟩
            · exact Or.inr ⟨ha, by assumption⟩
            · exact Or.inr ⟨ha, hc⟩⟩ }
  let b₀_site : Site d := Function.update (0 : Site d) ⟨0, hd⟩ (R : ℤ)
  have hb₀_box : b₀_site ∈ Box d R := mem_Box_iff.mpr fun j => by
    dsimp only [b₀_site]
    by_cases hj : j = ⟨0, hd⟩
    · subst hj; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hj]; simp
  have hb₀_bdy : b₀_site ∈ innerBoundary (Box d R) :=
    mem_innerBoundary_Box_iff.mpr ⟨hb₀_box, ⟨0, hd⟩, Or.inl (by dsimp only [b₀_site]; rw [Function.update_self])⟩
  have hb₀_img : boxToTorus hRL ⟨b₀_site, hb₀_box⟩ ∈ bdyImg :=
    Finset.mem_image.mpr ⟨⟨b₀_site, hb₀_box⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀_bdy⟩, rfl⟩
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
  have hcomp_top : ∀ ω₀ : Config {f : TorusSite d L × Fin d // f ∈ E₀},
      G₀.compCount ξ_top ω₀ =
      (regionGraph (Box d R)).compCount (wiredPartition (Box d R)) (fun e' => ω₀ (eMap.symm e')) := by
    intro ω₀
    let ωH : Config {e' : LatticeEdge d // e' ∈ inducedEdges (Box d R)} := fun e' => ω₀ (eMap.symm e')
    let cG := G₀.connSetoid ξ_top ω₀
    let cH := (regionGraph (Box d R)).connSetoid (wiredPartition (Box d R)) ωH
    have hmap_fwd : ∀ x y : {x : Site d // x ∈ Box d R},
        (regionGraph (Box d R)).connRel (wiredPartition (Box d R)) ωH x y →
        G₀.connRel ξ_top ω₀ (boxToTorus hRL x) (boxToTorus hRL y) := by
      intro x y hr; induction hr with
      | rel u v huv =>
        rcases huv with hw | ⟨e', he', hend⟩
        · rcases hw with rfl | ⟨hu, hv⟩
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr
              ⟨Or.inr (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩),
               Or.inr (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)⟩))
        · have hp' := edgeToTorus_endpoints hRL e'
          have hinv : edgeToTorus hRL e' = (eMap.symm e').1 := rfl
          rw [hinv] at hp'
          rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e', he', Or.inl ⟨h1 ▸ hp'.1, h2 ▸ hp'.2⟩⟩)
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e', he', Or.inr ⟨h1 ▸ hp'.1, h2 ▸ hp'.2⟩⟩)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    let proj (a : TorusSite d L) : {x : Site d // x ∈ Box d R} :=
      if h : a ∈ imgV then (Finset.mem_image.mp h).choose else ⟨b₀_site, hb₀_box⟩
    have hproj_box : ∀ x : {x : Site d // x ∈ Box d R}, proj (boxToTorus hRL x) = x := by
      intro x
      have hx : boxToTorus hRL x ∈ imgV := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      dsimp only [proj]; rw [dite_eq_left hx]
      exact boxToTorus_injective hRL (Finset.mem_image.mp hx).choose_spec.2
    have hproj_out : ∀ a : TorusSite d L, outOrBdy a → (proj a).1 ∈ innerBoundary (Box d R) := by
      intro a ha
      by_cases h : a ∈ imgV
      · rcases ha with hnot | hbdy
        · exact (hnot h).elim
        · dsimp only [proj]; rw [dite_eq_left h]
          obtain ⟨bx, hbx_f, hbx⟩ := Finset.mem_image.mp hbdy
          have hchoose : boxToTorus hRL (Finset.mem_image.mp h).choose = a :=
            (Finset.mem_image.mp h).choose_spec.2
          have heq := boxToTorus_injective hRL (hchoose.trans hbx.symm)
          exact (congrArg Subtype.val heq) ▸ (Finset.mem_filter.mp hbx_f).2
      · dsimp only [proj]; rw [dite_eq_right h]; exact hb₀_bdy
    have hmap_bwd : ∀ a b : TorusSite d L,
        G₀.connRel ξ_top ω₀ a b →
        (regionGraph (Box d R)).connRel (wiredPartition (Box d R)) ωH (proj a) (proj b) := by
      intro a b hr; induction hr with
      | rel u v huv =>
        rcases huv with hξ | ⟨f, hf, hend⟩
        · rcases hξ with rfl | ⟨hu, hv⟩
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨hproj_out u hu, hproj_out v hv⟩))
        · have hp' := edgeToTorus_endpoints hRL (eMap f)
          have hinv : edgeToTorus hRL (eMap f) = f.1 := congrArg Subtype.val (eMap.symm_apply_apply f)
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
    have hproj_rel : ∀ a : TorusSite d L, G₀.connRel ξ_top ω₀ (boxToTorus hRL (proj a)) a := by
      intro a
      by_cases h : a ∈ imgV
      · dsimp only [proj]; rw [dite_eq_left h]
        rw [(Finset.mem_image.mp h).choose_spec.2]; exact Relation.EqvGen.refl _
      · dsimp only [proj]; rw [dite_eq_right h]
        exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨Or.inr hb₀_img, Or.inl h⟩))
    let fE : Quotient cH ≃ Quotient cG :=
      { toFun := Quotient.lift (fun x => Quotient.mk cG (boxToTorus hRL x))
          (fun x y h => Quotient.sound (hmap_fwd x y h))
        invFun := Quotient.lift (fun a => Quotient.mk cH (proj a))
          (fun a b h => Quotient.sound (hmap_bwd a b h))
        left_inv := fun qx => Quotient.inductionOn qx fun x => by
          change Quotient.mk cH (proj (boxToTorus hRL x)) = Quotient.mk cH x; rw [hproj_box]
        right_inv := fun qa => Quotient.inductionOn qa fun a => Quotient.sound (hproj_rel a) }
    unfold compCount
    convert Fintype.card_congr fE.symm
  let fA : Config {e' : LatticeEdge d // e' ∈ inducedEdges (Box d R)} → ℝ :=
    fun ω => if A ω then 1 else 0
  have hexp_top : G₀.fkExpect ξ_top p q (fun ω₀ => fA (fun e' => ω₀ (eMap.symm e'))) =
      (regionGraph (Box d R)).fkEventProb (wiredPartition (Box d R)) p q A := by
    have hwt : ∀ ω₀ : Config {f : TorusSite d L × Fin d // f ∈ E₀},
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
        have hcard : Fintype.card {f : TorusSite d L × Fin d // f ∈ E₀} =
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
    have hprob : G₀.fkExpect ξ_top p q (fun ω₀ => fA (fun e' => ω₀ (eMap.symm e'))) =
        (regionGraph (Box d R)).fkExpect (wiredPartition (Box d R)) p q fA := by
      unfold fkExpect fkProb; rw [hZ]
      refine Finset.sum_bij (fun ω₀ _ => fun e' => ω₀ (eMap.symm e'))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => by funext f; simpa using congrFun h (eMap f))
        (fun ω₁ _ => ⟨fun f => ω₁ (eMap f), Finset.mem_univ _, by funext e'; simp⟩)
        (fun ω₀ _ => by rw [hwt ω₀])
    rw [hprob]
    unfold fkExpect fkEventProb
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [fA]; by_cases h : A ω
    · rw [ite_eq_left h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_left h, mul_one]
    · rw [ite_eq_right h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_right h, mul_zero]
  have hprob_G : G.fkEventProb freePartition p q (fun ω => A (torusRestrictBox hRL ω)) =
      G.fkExpect freePartition p q (fun ω => fA (torusRestrictBox hRL ω)) := by
    unfold fkEventProb fkExpect; refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [fA]; by_cases h : A (torusRestrictBox hRL ω)
    · rw [ite_eq_left h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_left h, mul_one]
    · rw [ite_eq_right h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_right h, mul_zero]
  rw [hprob_G, fkExpect_tower_exterior G freePartition E₀ hp0 hp1 hq0]
  have hsum1 := G.sum_fkProb_eq_one freePartition hp0.le hp1.le hq0
  calc ∑ η, G.fkProb freePartition p q η *
          G₀.fkExpect (extPartition G freePartition E₀ η) p q
            (fun ω₀ => fA (torusRestrictBox hRL (spliceCfg E₀ ω₀ η)))
      ≤ ∑ η, G.fkProb freePartition p q η *
          G₀.fkExpect ξ_top p q (fun ω₀ => fA (fun e' => ω₀ (eMap.symm e'))) := by
        refine Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left ?_
          (G.fkProb_nonneg freePartition hp0.le hp1.le hq0 η)
        have hsp : (fun ω₀ => fA (torusRestrictBox hRL (spliceCfg E₀ ω₀ η))) =
            (fun ω₀ => fA (fun e' => ω₀ (eMap.symm e'))) :=
          funext fun ω₀ => congrArg fA (funext fun e' => by
            have hm : edgeToTorus hRL e' ∈ E₀ := (eMap.symm e').2
            dsimp only [torusRestrictBox, spliceCfg]; rw [dite_eq_left hm]; rfl)
        rw [hsp]
        exact G₀.fk_mono (hle_top η) hp0.le le_rfl hp1.le hq (fun ω₁ ω₂ hle => by
          dsimp only [fA]
          by_cases h1 : A (fun e' => ω₁ (eMap.symm e'))
          · rw [ite_eq_left h1, ite_eq_left (hA_inc _ _ (fun e' he' => hle (eMap.symm e') he') h1)]
          · rw [ite_eq_right h1]; split_ifs <;> norm_num)
    _ = (regionGraph (Box d R)).fkEventProb (wiredPartition (Box d R)) p q A := by
        rw [← Finset.sum_mul, hsum1, one_mul, hexp_top]

/-! ### 2. Finite-Volume Box Arm Disconnection Probability `hBox` -/

/-- Event that some vertex of `Box d k` connects to `innerBoundary (Box d M)` inside `Box d M`. -/
def boxArmEvent {d k M : ℕ} (hkM : k ≤ M)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d M)}) : Prop :=
  ∃ x : {w : Site d // w ∈ Box d M}, x.1 ∈ Box d k ∧
    ∃ y : {w : Site d // w ∈ Box d M}, y.1 ∈ innerBoundary (Box d M) ∧
      (regionGraph (Box d M)).connRel freePartition ω x y

/-- Probability `φ^1_{B_M, p, q}(B_k ↔ ∂B_M)`. -/
noncomputable def wiredBoxArmProb (d k M : ℕ) (p q : ℝ) : ℝ :=
  if h : k ≤ M then
    (regionGraph (Box d M)).fkEventProb (wiredPartition (Box d M)) p q (boxArmEvent h)
  else 0

/-- Finite-volume disconnection probability `h_k(p, M) = 1 - φ^1_{B_M, p, q}(B_k ↔ ∂B_M)`. -/
noncomputable def hBox (d k M : ℕ) (p q : ℝ) : ℝ :=
  1 - wiredBoxArmProb d k M p q

lemma boxArmEvent_inc {d k M : ℕ} (hkM : k ≤ M) :
    ∀ ω₁ ω₂, ω₁ ≤ ω₂ → boxArmEvent (d := d) hkM ω₁ → boxArmEvent hkM ω₂ := by
  rintro ω₁ ω₂ hle ⟨x, hxk, y, hyb, hcr⟩
  exact ⟨x, hxk, y, hyb, connRel_mono_cfg _ freePartition hle hcr⟩

lemma wiredBoxArmProb_nonneg (d k M : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) :
    0 ≤ wiredBoxArmProb d k M p q := by
  unfold wiredBoxArmProb; split_ifs with h
  · exact (regionGraph (Box d M)).fkEventProb_nonneg _ hp0 hp1 hq0 _
  · rfl

lemma wiredBoxArmProb_le_one (d k M : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) :
    wiredBoxArmProb d k M p q ≤ 1 := by
  unfold wiredBoxArmProb; split_ifs with h
  · exact (regionGraph (Box d M)).fkEventProb_le_one _ hp0 hp1 hq0 _
  · norm_num

lemma hBox_nonneg (d k M : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) :
    0 ≤ hBox d k M p q := by
  unfold hBox; linarith [wiredBoxArmProb_le_one d k M hp0 hp1 hq0]

lemma hBox_le_one (d k M : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) :
    hBox d k M p q ≤ 1 := by
  unfold hBox; linarith [wiredBoxArmProb_nonneg d k M hp0 hp1 hq0]

lemma wiredArmProb_le_wiredBoxArmProb {d k M : ℕ} (hkM : k ≤ M)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) :
    wiredArmProb d M p q ≤ wiredBoxArmProb d k M p q := by
  unfold wiredArmProb wiredBoxArmProb; rw [dite_eq_left hkM]
  unfold fkEventProb
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ∃ y : {x : Site d // x ∈ Box d M}, y.1 ∈ innerBoundary (Box d M) ∧
      (regionGraph (Box d M)).connRel freePartition ω ⟨0, zero_mem_Box d M⟩ y
  · obtain ⟨y, hyb, hcr⟩ := h
    have h' : boxArmEvent hkM ω := ⟨⟨0, zero_mem_Box d M⟩, zero_mem_Box d k, y, hyb, hcr⟩
    rw [ite_eq_left ⟨y, hyb, hcr⟩, ite_eq_left h']
  · rw [ite_eq_right h]; split_ifs
    · exact (regionGraph (Box d M)).fkProb_nonneg _ hp0 hp1 hq0 ω
    · rfl

lemma theta_le_wiredBoxArmProb {d k M : ℕ} (hkM : k ≤ M)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q) :
    theta d p q ≤ wiredBoxArmProb d k M p q :=
  (theta_le_wiredArmProb d M hp0 hp1 hq).trans
    (wiredArmProb_le_wiredBoxArmProb hkM hp0 hp1 (lt_of_lt_of_le one_pos hq))

lemma hBox_mono_M {d k M₁ M₂ : ℕ} (hk1 : k ≤ M₁) (h12 : M₁ ≤ M₂)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    hBox d k M₁ p q ≤ hBox d k M₂ p q := by
  unfold hBox wiredBoxArmProb
  rw [dite_eq_left hk1, dite_eq_left (hk1.trans h12)]
  have hsub : Box d M₁ ⊆ Box d M₂ := Box_subset_Box_lat h12
  have hbd : ∀ z : Site d, z ∈ Box d M₁ → z ∈ innerBoundary (Box d M₂) → z ∈ innerBoundary (Box d M₁) := by
    intro z hz hzb; rw [mem_innerBoundary_Box_iff] at hzb ⊢
    obtain ⟨_, i, hi | hi⟩ := hzb
    · exact ⟨hz, i, Or.inl (by have := mem_Box_iff.mp hz i; omega)⟩
    · exact ⟨hz, i, Or.inr (by have := mem_Box_iff.mp hz i; omega)⟩
  have hres_imp : ∀ ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d M₂)},
      boxArmEvent (hk1.trans h12) ω →
      boxArmEvent hk1 (fun e => ω ⟨e.1, by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1', h2'⟩, hsub hd'⟩⟩) := by
    rintro ω ⟨x, hxk, y, hyb, hcr⟩
    have hx1 : x.1 ∈ Box d M₁ := Box_subset_Box_lat hk1 hxk
    obtain ⟨y', hy'b, hcr'⟩ := arm_restrict_to_subbox hsub hx1 hbd ω ⟨y, hyb, hcr⟩
    exact ⟨⟨x.1, hx1⟩, hxk, y', hy'b, hcr'⟩
  have hle1 : (regionGraph (Box d M₂)).fkEventProb (wiredPartition (Box d M₂)) p q (boxArmEvent (hk1.trans h12)) ≤
      (regionGraph (Box d M₂)).fkEventProb (wiredPartition (Box d M₂)) p q (fun ω =>
        boxArmEvent hk1 (fun e => ω ⟨e.1, by
          rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1', h2'⟩, hsub hd'⟩⟩)) := by
    unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : boxArmEvent (hk1.trans h12) ω
    · rw [ite_eq_left h, ite_eq_left (hres_imp ω h)]
    · rw [ite_eq_right h]; split_ifs
      · exact (regionGraph (Box d M₂)).fkProb_nonneg _ hp0.le hp1.le (lt_of_lt_of_le one_pos hq) ω
      · rfl
  have hle2 := region_le_wired hsub (wiredPartition (Box d M₂))
    (fun u v hr => by
      rcases hr with rfl | ⟨hu, hv⟩
      · exact Or.inl rfl
      · have hnot : ∀ w : Site d, w ∈ innerBoundary (Box d M₂) → w ∉ Box d M₁ ∨ w ∈ innerBoundary (Box d M₁) :=
          fun w hw => by by_cases hm : w ∈ Box d M₁; exact Or.inr (hbd w hm hw); exact Or.inl hm
        rcases hnot u.1 hu with h1 | h1 <;> rcases hnot v.1 hv with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
    hp0 hp1 hq (boxArmEvent hk1) (boxArmEvent_inc hk1)
  linarith

lemma hBox_anti_k {d k₁ k₂ M : ℕ} (h12 : k₁ ≤ k₂) (hk2 : k₂ ≤ M)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) :
    hBox d k₂ M p q ≤ hBox d k₁ M p q := by
  unfold hBox wiredBoxArmProb
  rw [dite_eq_left (h12.trans hk2), dite_eq_left hk2]
  have hle : (regionGraph (Box d M)).fkEventProb (wiredPartition (Box d M)) p q (boxArmEvent (h12.trans hk2)) ≤
      (regionGraph (Box d M)).fkEventProb (wiredPartition (Box d M)) p q (boxArmEvent hk2) := by
    unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : boxArmEvent (h12.trans hk2) ω
    · obtain ⟨x, hxk, y, hyb, hcr⟩ := h
      rw [ite_eq_left ⟨x, hxk, y, hyb, hcr⟩, ite_eq_left ⟨x, Box_subset_Box_lat h12 hxk, y, hyb, hcr⟩]
    · rw [ite_eq_right h]; split_ifs
      · exact (regionGraph (Box d M)).fkProb_nonneg _ hp0 hp1 hq0 ω
      · rfl
  linarith

lemma hBox_anti_p {d k M : ℕ} (hkM : k ≤ M) {p₁ p₂ q : ℝ}
    (hp0 : 0 ≤ p₁) (hp : p₁ ≤ p₂) (hp1 : p₂ ≤ 1) (hq : 1 ≤ q) :
    hBox d k M p₂ q ≤ hBox d k M p₁ q := by
  unfold hBox wiredBoxArmProb; rw [dite_eq_left hkM, dite_eq_left hkM]
  have h := (regionGraph (Box d M)).fkEventProb_mono_param
    (ξ₁ := wiredPartition (Box d M)) (ξ₂ := wiredPartition (Box d M))
    le_rfl hp0 hp hp1 hq (boxArmEvent_inc hkM)
  linarith

lemma hBox_continuousOn (d k M : ℕ) (hkM : k ≤ M) {q a b : ℝ}
    (hq0 : 0 < q) (ha0 : 0 < a) (hb1 : b < 1) :
    ContinuousOn (fun t => hBox d k M t q) (Set.Icc a b) := by
  classical
  have heq : (fun t => hBox d k M t q) =
      (fun t => 1 - (regionGraph (Box d M)).fkExpect (wiredPartition (Box d M)) t q
        (fun ω => if boxArmEvent hkM ω then 1 else 0)) := by
    funext t; unfold hBox wiredBoxArmProb; rw [dite_eq_left hkM]; congr 1
    unfold fkEventProb fkExpect; exact Finset.sum_congr rfl fun ω _ => by
      dsimp only; by_cases h : boxArmEvent hkM ω
      · rw [ite_eq_left h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_left h, mul_one]
      · rw [ite_eq_right h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_right h, mul_zero]
  rw [heq]
  exact continuousOn_const.sub (((regionGraph (Box d M)).continuousOn_fkExpect _ hq0 _).mono
    (fun t ht => ⟨lt_of_lt_of_le ha0 ht.1, lt_of_le_of_lt ht.2 hb1⟩))

/-! ### 3. Infinite-Volume Arm Disconnection `hInf` & Simplex Iteration -/

/-- Infinite-volume disconnection probability
`h_k(p) = 1 - inf_{M ≥ k} φ^1_{B_M, p, q}(B_k ↔ ∂B_M) = sup_{M ≥ k} hBox d k M p q`. -/
noncomputable def hInf (d k : ℕ) (p q : ℝ) : ℝ :=
  1 - sInf {r : ℝ | ∃ M : ℕ, k ≤ M ∧ r = wiredBoxArmProb d k M p q}

lemma hBox_le_hInf {d k M : ℕ} (hkM : k ≤ M) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) :
    hBox d k M p q ≤ hInf d k p q := by
  unfold hBox hInf
  have hbdd : BddBelow {r : ℝ | ∃ M' : ℕ, k ≤ M' ∧ r = wiredBoxArmProb d k M' p q} :=
    ⟨0, by rintro _ ⟨M', _, rfl⟩; exact wiredBoxArmProb_nonneg d k M' hp0 hp1 hq0⟩
  linarith [csInf_le hbdd ⟨M, hkM, rfl⟩]

lemma hInf_nonneg (d k : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) :
    0 ≤ hInf d k p q :=
  (hBox_nonneg d k k hp0 hp1 hq0).trans (hBox_le_hInf le_rfl hp0 hp1 hq0)

lemma hInf_le_one (d k : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) :
    hInf d k p q ≤ 1 := by
  unfold hInf
  have hne : {r : ℝ | ∃ M' : ℕ, k ≤ M' ∧ r = wiredBoxArmProb d k M' p q}.Nonempty :=
    ⟨wiredBoxArmProb d k k p q, k, le_rfl, rfl⟩
  linarith [le_csInf hne (by rintro _ ⟨M', _, rfl⟩; exact wiredBoxArmProb_nonneg d k M' hp0 hp1 hq0)]

lemma hInf_anti_p (d k : ℕ) {p₁ p₂ q : ℝ}
    (hp0 : 0 ≤ p₁) (hp : p₁ ≤ p₂) (hp1 : p₂ ≤ 1) (hq : 1 ≤ q) :
    hInf d k p₂ q ≤ hInf d k p₁ q := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  unfold hInf
  have hne : {r : ℝ | ∃ M' : ℕ, k ≤ M' ∧ r = wiredBoxArmProb d k M' p₁ q}.Nonempty :=
    ⟨wiredBoxArmProb d k k p₁ q, k, le_rfl, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ M' : ℕ, k ≤ M' ∧ r = wiredBoxArmProb d k M' p₁ q} :=
    ⟨0, by rintro _ ⟨M', _, rfl⟩; exact wiredBoxArmProb_nonneg d k M' hp0 (hp.trans hp1) hq0⟩
  have hle : sInf {r : ℝ | ∃ M' : ℕ, k ≤ M' ∧ r = wiredBoxArmProb d k M' p₁ q} ≤
      sInf {r : ℝ | ∃ M' : ℕ, k ≤ M' ∧ r = wiredBoxArmProb d k M' p₂ q} := by
    refine le_csInf ⟨wiredBoxArmProb d k k p₂ q, k, le_rfl, rfl⟩ ?_
    rintro _ ⟨M', hM', rfl⟩
    refine (csInf_le hbdd ⟨M', hM', rfl⟩).trans ?_
    unfold wiredBoxArmProb; rw [dite_eq_left hM', dite_eq_left hM']
    exact (regionGraph (Box d M')).fkEventProb_mono_param
      (ξ₁ := wiredPartition (Box d M')) (ξ₂ := wiredPartition (Box d M'))
      le_rfl hp0 hp hp1 hq (boxArmEvent_inc hM')
  linarith

lemma hInf_anti_k {d k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    hInf d k₂ p q ≤ hInf d k₁ p q := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  unfold hInf
  have hle : sInf {r : ℝ | ∃ M' : ℕ, k₁ ≤ M' ∧ r = wiredBoxArmProb d k₁ M' p q} ≤
      sInf {r : ℝ | ∃ M' : ℕ, k₂ ≤ M' ∧ r = wiredBoxArmProb d k₂ M' p q} := by
    refine le_csInf ⟨wiredBoxArmProb d k₂ k₂ p q, k₂, le_rfl, rfl⟩ ?_
    rintro _ ⟨M', hM', rfl⟩
    have h1 := hBox_le_hInf (d := d) (h12.trans hM') hp0.le hp1.le hq0
    have h2 := hBox_anti_k (d := d) h12 hM' hp0.le hp1.le hq0
    unfold hInf hBox at h1 h2; linarith
  linarith

/-- Given `p ∈ (0, 1)` and `q ≥ 1`, produces `M₀ ≥ k` such that `hBox d k M p q ≥ hInf d k p q - ε` for all `M ≥ M₀`. -/
lemma exists_M_hBox_ge_hInf_sub' {d k : ℕ} {p q ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) (hε : 0 < ε) :
    ∃ M₀ : ℕ, k ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → hInf d k p q - ε ≤ hBox d k M p q := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  unfold hInf
  have hne : {r : ℝ | ∃ M' : ℕ, k ≤ M' ∧ r = wiredBoxArmProb d k M' p q}.Nonempty :=
    ⟨wiredBoxArmProb d k k p q, k, le_rfl, rfl⟩
  obtain ⟨r, ⟨M₀, hkM₀, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne (by linarith : sInf _ < sInf _ + ε)
  refine ⟨M₀, hkM₀, fun M hM => ?_⟩
  have hm := hBox_mono_M (d := d) hkM₀ hM hp0 hp1 hq
  unfold hBox at hm ⊢; linarith

/-- Finite Riemann-sum approximation of `∫ s in u..v, hInf d k s q` from below by `hBox`. -/
lemma exists_M_integral_hBox_ge_hInf_sub {d k : ℕ} {q u v ε : ℝ}
    (hq : 1 ≤ q) (hu0 : 0 < u) (huv : u ≤ v) (hv1 : v < 1) (hε : 0 < ε) :
    ∃ M₀ : ℕ, k ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      (∫ s in u..v, hInf d k s q) - ε ≤ ∫ s in u..v, hBox d k M s q := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  by_cases heq : u = v
  · subst heq; exact ⟨k, le_rfl, fun _ _ => by simp; linarith⟩
  have huv_lt : u < v := lt_of_le_of_ne huv heq
  let N : ℕ := max 1 (Nat.ceil (2 * (v - u) / ε))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have h1 : 1 ≤ N := le_max_left _ _
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
  let hstep_sz : ℝ := (v - u) / (N : ℝ)
  have hstep_pos : 0 < hstep_sz := by positivity
  let pt (i : ℕ) : ℝ := u + (i : ℝ) * hstep_sz
  have hpt_mem : ∀ i ≤ N, pt i ∈ Set.Icc u v := fun i hi => by
    dsimp only [pt]; constructor
    · linarith [mul_nonneg (Nat.cast_nonneg i) hstep_pos.le]
    · have : (i : ℝ) * hstep_sz ≤ (N : ℝ) * hstep_sz :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hstep_pos.le
      have hN_eq : (N : ℝ) * hstep_sz = v - u := by dsimp only [hstep_sz]; field_simp
      linarith
  have hpt_0 : pt 0 = u := by simp [pt]
  have hpt_N : pt N = v := by dsimp only [pt, hstep_sz]; field_simp; ring
  have hpt_le : ∀ i : ℕ, pt i ≤ pt (i + 1) := fun i => by
    dsimp only [pt]; push_cast; linarith
  -- Choose `M₀` large enough for all `N + 1` grid points simultaneously.
  have hM_fin : ∀ m : ℕ, ∃ M₀ : ℕ, k ≤ M₀ ∧ ∀ i ≤ m, ∀ M ≥ M₀,
      i ≤ N → hInf d k (pt i) q - ε / (2 * (v - u)) ≤ hBox d k M (pt i) q := by
    intro m; induction m with
    | zero =>
      obtain ⟨M₀, hkM₀, hM₀⟩ := exists_M_hBox_ge_hInf_sub'
        (lt_of_lt_of_le hu0 (hpt_mem 0 (Nat.zero_le N)).1)
        (lt_of_le_of_lt (hpt_mem 0 (Nat.zero_le N)).2 hv1) hq (by positivity : 0 < ε / (2 * (v - u)))
      exact ⟨M₀, hkM₀, fun i hi M hM _ => by have := Nat.eq_zero_of_le_zero hi; subst this; exact hM₀ M hM⟩
    | succ m ih =>
      obtain ⟨M₁, hkM₁, hM₁⟩ := ih
      by_cases hmN : m + 1 ≤ N
      · obtain ⟨M₂, _, hM₂⟩ := exists_M_hBox_ge_hInf_sub'
          (lt_of_lt_of_le hu0 (hpt_mem (m + 1) hmN).1)
          (lt_of_le_of_lt (hpt_mem (m + 1) hmN).2 hv1) hq (by positivity : 0 < ε / (2 * (v - u)))
        refine ⟨max M₁ M₂, hkM₁.trans (le_max_left _ _), fun i hi M hM hiN => ?_⟩
        by_cases h : i = m + 1
        · subst h; exact hM₂ M ((le_max_right _ _).trans hM)
        · exact hM₁ i (by omega) M ((le_max_left _ _).trans hM) hiN
      · exact ⟨M₁, hkM₁, fun i hi M hM hiN => hM₁ i (by omega) M hM hiN⟩
  obtain ⟨M₀, hkM₀, hM₀⟩ := hM_fin N
  refine ⟨M₀, hkM₀, fun M hM => ?_⟩
  have hanti_inf : AntitoneOn (fun s => hInf d k s q) (Set.Icc u v) :=
    fun s hs t ht hst => hInf_anti_p d k (hu0.le.trans hs.1) hst (ht.2.trans hv1.le) hq
  have hint_inf : ∀ i < N, IntervalIntegrable (fun s => hInf d k s q) volume (pt i) (pt (i + 1)) :=
    fun i hi => (hanti_inf.mono (by
      rw [Set.uIcc_of_le (hpt_le i)]
      exact Set.Icc_subset_Icc (hpt_mem i hi.le).1 (hpt_mem (i + 1) hi).2)).intervalIntegrable
  have hint_box : ∀ i < N, IntervalIntegrable (fun s => hBox d k M s q) volume (pt i) (pt (i + 1)) :=
    fun i hi => (hBox_continuousOn d k M (hkM₀.trans hM) hq0 hu0 hv1).mono
      (by rw [Set.uIcc_of_le (hpt_le i)]; exact Set.Icc_subset_Icc (hpt_mem i hi.le).1 (hpt_mem (i + 1) hi).2)
      |>.intervalIntegrable
  -- Bound each subinterval integral by the endpoint values using monotonicity.
  have hsub_inf : ∀ i < N, (∫ s in pt i..pt (i + 1), hInf d k s q) ≤ hstep_sz * hInf d k (pt i) q := by
    intro i hi
    calc _ ≤ ∫ _s in pt i..pt (i + 1), hInf d k (pt i) q :=
          intervalIntegral.integral_mono_on (μ := volume) (hpt_le i) (hint_inf i hi) intervalIntegrable_const
            fun s hs => hanti_inf (hpt_mem i hi.le) ⟨(hpt_mem i hi.le).1.trans hs.1, hs.2.trans (hpt_mem (i + 1) hi).2⟩ hs.1
      _ = hstep_sz * hInf d k (pt i) q := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [pt]; push_cast; ring
  have hsub_box : ∀ i < N, hstep_sz * hBox d k M (pt (i + 1)) q ≤ ∫ s in pt i..pt (i + 1), hBox d k M s q := by
    intro i hi
    calc hstep_sz * hBox d k M (pt (i + 1)) q
        = ∫ _s in pt i..pt (i + 1), hBox d k M (pt (i + 1)) q := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [pt]; push_cast; ring
      _ ≤ ∫ s in pt i..pt (i + 1), hBox d k M s q :=
          intervalIntegral.integral_mono_on (μ := volume) (hpt_le i) intervalIntegrable_const (hint_box i hi)
            fun s hs => hBox_anti_p (hkM₀.trans hM) (hu0.le.trans ((hpt_mem i hi.le).1.trans hs.1))
              hs.2 ((hpt_mem (i + 1) hi).2.trans hv1.le) hq
  have hsum_inf : (∫ s in u..v, hInf d k s q) = ∑ i ∈ Finset.range N, ∫ s in pt i..pt (i + 1), hInf d k s q := by
    rw [← hpt_0, ← hpt_N]
    exact (intervalIntegral.sum_integral_adjacent_intervals hint_inf).symm
  have hsum_box : (∫ s in u..v, hBox d k M s q) = ∑ i ∈ Finset.range N, ∫ s in pt i..pt (i + 1), hBox d k M s q := by
    rw [← hpt_0, ← hpt_N]
    exact (intervalIntegral.sum_integral_adjacent_intervals hint_box).symm
  -- Telescoping difference `∑ (hInf(pt i) - hInf(pt (i+1))) = hInf(u) - hInf(v) ≤ 1`.
  have htel : ∑ i ∈ Finset.range N, (hInf d k (pt i) q - hInf d k (pt (i + 1)) q) ≤ 1 := by
    have h1 := Finset.sum_range_sub (fun i => hInf d k (pt (N - i)) q) N
    have h2 : ∑ i ∈ Finset.range N, (hInf d k (pt i) q - hInf d k (pt (i + 1)) q) =
        hInf d k (pt 0) q - hInf d k (pt N) q := by
      have := Finset.sum_range_sub' (fun i => hInf d k (pt i) q) N
      exact this
    rw [h2, hpt_0, hpt_N]
    linarith [hInf_le_one d k hu0.le (huv.trans hv1.le) hq0, hInf_nonneg d k (hu0.le.trans huv) hv1.le hq0]
  have hgrid_bd : hstep_sz ≤ ε / 2 := by
    have h1 : 2 * (v - u) / ε ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _))
    have h2 := (div_le_iff₀ hε).mp h1
    dsimp only [hstep_sz]; rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
  suffices hdiff : (∫ s in u..v, hInf d k s q) - (∫ s in u..v, hBox d k M s q) ≤ ε by linarith
  calc (∫ s in u..v, hInf d k s q) - (∫ s in u..v, hBox d k M s q)
      = ∑ i ∈ Finset.range N, ((∫ s in pt i..pt (i + 1), hInf d k s q) -
          (∫ s in pt i..pt (i + 1), hBox d k M s q)) := by
        rw [hsum_inf, hsum_box, ← Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ Finset.range N, (hstep_sz * hInf d k (pt i) q - hstep_sz * hBox d k M (pt (i + 1)) q) :=
        Finset.sum_le_sum fun i hi => by
          have hiN := Finset.mem_range.mp hi
          linarith [hsub_inf i hiN, hsub_box i hiN]
    _ ≤ ∑ i ∈ Finset.range N, (hstep_sz * (hInf d k (pt i) q - hInf d k (pt (i + 1)) q) +
          hstep_sz * (ε / (2 * (v - u)))) :=
        Finset.sum_le_sum fun i hi => by
          have hiN := Finset.mem_range.mp hi
          have hg := hM₀ (i + 1) hiN M hM hiN
          nlinarith
    _ = hstep_sz * ∑ i ∈ Finset.range N, (hInf d k (pt i) q - hInf d k (pt (i + 1)) q) +
          (N : ℝ) * (hstep_sz * (ε / (2 * (v - u)))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ hstep_sz * 1 + ε / 2 := by
        have hN_eq : (N : ℝ) * hstep_sz = v - u := by dsimp only [hstep_sz]; field_simp
        have h2 : (N : ℝ) * (hstep_sz * (ε / (2 * (v - u)))) = ε / 2 := by
          rw [← mul_assoc, hN_eq]; field_simp
        rw [h2]; linarith [mul_le_mul_of_nonneg_left htel hstep_pos.le]
    _ ≤ ε := by linarith

/-- Factorial upper bound `j! ≤ j^j`. -/
lemma factorial_le_pow_self (j : ℕ) : j.factorial ≤ j ^ j := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (n + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ n) n))

/-- Simplex iteration lemma for a function `h : ℕ → ℝ → ℝ` independent of `M`. -/
lemma simplex_iter_inf {h : ℕ → ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hc : 0 ≤ c)
    (hh_anti : ∀ k, AntitoneOn (h k) (Set.Icc a b))
    (hstep : ∀ k t, 1 ≤ k → t ∈ Set.Icc a b →
      c * (∫ s in t..b, h (2 * k) s) ≤ h k t) :
    ∀ (j k : ℕ), 1 ≤ k → ∀ t ∈ Set.Icc a b,
      (c * (b - t)) ^ j / (j.factorial : ℝ) * h (2 ^ j * k) b ≤ h k t := by
  intro j
  induction j with
  | zero =>
    intro k _ t ht
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
    exact hh_anti k ht ⟨hab, le_rfl⟩ ht.2
  | succ j ih =>
    intro k hk t ht
    have hrad : 2 ^ j * (2 * k) = 2 ^ (j + 1) * k := by rw [pow_succ]; ring
    have hpt : ∀ s ∈ Set.Icc t b,
        (c * (b - s)) ^ j / (j.factorial : ℝ) * h (2 ^ (j + 1) * k) b ≤ h (2 * k) s := by
      intro s hs
      have hih := ih (2 * k) (by omega) s ⟨ht.1.trans hs.1, hs.2⟩
      rwa [hrad] at hih
    have hint_rhs : IntervalIntegrable (h (2 * k)) volume t b :=
      ((hh_anti (2 * k)).mono (by rw [Set.uIcc_of_le ht.2]; exact Set.Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable
    have hint_lhs : IntervalIntegrable (fun s => (c * (b - s)) ^ j / (j.factorial : ℝ) *
        h (2 ^ (j + 1) * k) b) volume t b :=
      ((((continuous_const.mul (continuous_const.sub continuous_id)).pow j).div_const _ |>.mul continuous_const).continuousOn).intervalIntegrable
    have hint_le := intervalIntegral.integral_mono_on (μ := volume) ht.2 hint_lhs hint_rhs hpt
    have heval : (∫ s in t..b, (b - s) ^ j) = (b - t) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
      have hderiv : ∀ s ∈ Set.uIcc t b,
          HasDerivAt (fun x => -(b - x) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) ((b - s) ^ j) s := by
        intro s _
        have h1 : HasDerivAt (fun x => b - x) (0 - 1) s := (hasDerivAt_const s b).sub (hasDerivAt_id s)
        have h2 := ((h1.pow (j + 1)).neg).div_const ((j + 1 : ℕ) : ℝ)
        have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        refine h2.congr_deriv ?_
        have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
        have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel]; field_simp; ring
      have hc' : ContinuousOn (fun s => (b - s) ^ j) (Set.uIcc t b) :=
        ((continuous_const.sub continuous_id).pow j).continuousOn
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc'.intervalIntegrable]
      simp [sub_self]; ring
    have hcalc : c * (∫ s in t..b, (c * (b - s)) ^ j / (j.factorial : ℝ) *
        h (2 ^ (j + 1) * k) b) =
        (c * (b - t)) ^ (j + 1) / ((j + 1).factorial : ℝ) * h (2 ^ (j + 1) * k) b := by
      have hpull : (∫ s in t..b, (c * (b - s)) ^ j / (j.factorial : ℝ) * h (2 ^ (j + 1) * k) b) =
          (c ^ j / (j.factorial : ℝ) * h (2 ^ (j + 1) * k) b) * (∫ s in t..b, (b - s) ^ j) := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; funext s; rw [mul_pow]; ring
      rw [hpull, heval, Nat.factorial_succ, Nat.cast_mul, mul_pow c (b - t) (j + 1),
          pow_succ c j, pow_succ (b - t) j]
      have hf1 : (j.factorial : ℝ) ≠ 0 := by positivity
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    calc (c * (b - t)) ^ (j + 1) / ((j + 1).factorial : ℝ) * h (2 ^ (j + 1) * k) b
        = c * (∫ s in t..b, (c * (b - s)) ^ j / (j.factorial : ℝ) * h (2 ^ (j + 1) * k) b) := hcalc.symm
      _ ≤ c * (∫ s in t..b, h (2 * k) s) := mul_le_mul_of_nonneg_left hint_le hc
      _ ≤ h k t := hstep k t hk ht

set_option maxHeartbeats 2400000 in
/-- **§2 Lemma `local` (power-law decay of `h_k`)**:
On any nontrivial compact interval `[p_a, p_b] ⊂ (pc d q, 1)` (`d ≥ 1`, `q ≥ 1`),
there exist `C_h > 0` and `c_h > 0` such that for all `k ≥ 1` and all `N_ext ≥ k`,
  `hBox d k N_ext p_b q ≤ C_h * (k : ℝ) ^ (-c_h)`. -/
theorem fk_power_law_h {d : ℕ} (hd : 0 < d) {q p_a p_b : ℝ}
    (hq : 1 ≤ q) (hpc_lt : pc d q < p_a) (hpab : p_a < p_b) (hpb1 : p_b < 1) :
    ∃ (C_h c_h : ℝ), 0 < C_h ∧ 0 < c_h ∧
      ∀ (k N_ext : ℕ), 1 ≤ k → k ≤ N_ext →
        hBox d k N_ext p_b q ≤ C_h * (k : ℝ) ^ (-c_h) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hpa0 : 0 < p_a := lt_of_le_of_lt (show 0 ≤ pc d q from Real.sInf_nonneg fun _ hp => hp.1.1) hpc_lt
  have hpb0 : 0 < p_b := lt_trans hpa0 hpab
  have hθ_pos : 0 < theta d p_a q := by
    have h1 : theta d 1 q = 1 := by
      unfold theta
      have hset : {r : ℝ | ∃ n : ℕ, r = wiredArmProb d n 1 q} = {1} := by
        ext r; constructor
        · rintro ⟨n, rfl⟩
          exact le_antisymm (wiredArmProb_le_one d n (by norm_num) (by norm_num) hq) (wiredArmProb_one hd n hq)
        · rintro rfl
          exact ⟨0, (le_antisymm (wiredArmProb_le_one d 0 (by norm_num) (by norm_num) hq) (wiredArmProb_one hd 0 hq)).symm⟩
      rw [hset, csInf_singleton]
    have hne : {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < theta d p q}.Nonempty :=
      ⟨1, ⟨by norm_num, by norm_num⟩, by rw [h1]; norm_num⟩
    obtain ⟨p₀, ⟨hp₀_mem, hθ₀⟩, hp₀_lt⟩ := exists_lt_of_csInf_lt hne hpc_lt
    exact lt_of_lt_of_le hθ₀ (theta_mono_p d hp₀_mem.1 hp₀_lt.le (lt_trans hpab hpb1).le hq)
  let cfe : ℝ := (p_a / (p_a + q * (1 - p_a))) * (1 - p_b)
  have hcfe_pos : 0 < cfe := by
    have h1 : 0 < p_a + q * (1 - p_a) := by nlinarith [lt_trans hpab hpb1]
    have h2 : 0 < 1 - p_b := by linarith
    positivity
  let c_lvl : ℝ := min (cfe * (d : ℝ) / (2048 * Real.log 3)) (1 / ((d : ℝ) + 1))
  have hclvl_pos : 0 < c_lvl := lt_min (by have : 0 < Real.log 3 := Real.log_pos (by norm_num); positivity) (by positivity)
  -- Threshold `k₀ ≥ 4` for `fk_level_set_ineq` at `b = k^(-d/2)`.
  have hk0_exists : ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      let b : ℝ := (k : ℝ) ^ (-(d : ℝ) / 2)
      b ≤ (1 : ℝ) / 65536 ∧
      2 * (2 * b ^ ((1 : ℝ) / 4)) / cfe < 1 ∧
      (2 * (2 * b ^ ((1 : ℝ) / 4)) / cfe) ^ ((1 : ℝ) / 4) ≤
        4 * Real.log 3 / Real.log (cfe / (2 * (2 * b ^ ((1 : ℝ) / 4)))) ∧
      4 * (2 * b ^ ((1 : ℝ) / 4)) ≤ cfe ^ 2 := by
    let a_max : ℝ := min (1 / 2) (min (cfe / 4) (cfe ^ 2 / 4))
    have ham_pos : 0 < a_max := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    let L3 : ℝ := 4 * Real.log 3
    have hL3_pos : 0 < L3 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
    let η : ℝ := min (1 / 2) (min (a_max / 2) ((L3 / 8) ^ (8 : ℕ)))
    have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    let ε : ℝ := min ((1 : ℝ) / 65536) ((cfe * η / 4) ^ (4 : ℕ))
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    let k₀ : ℕ := max 4 (Nat.ceil (ε ^ (-(2 : ℝ) / (d : ℝ))))
    refine ⟨k₀, le_max_left _ _, fun k hk => ?_⟩
    set b : ℝ := (k : ℝ) ^ (-(d : ℝ) / 2)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 4 ≤ k := (le_max_left _ _).trans hk
      exact_mod_cast (show 0 < k by omega)
    have hb_pos : 0 < b := Real.rpow_pos_of_pos hk_pos _
    have hb_le : b ≤ ε := by
      have hge : ε ^ (-(2 : ℝ) / (d : ℝ)) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hk))
      calc (k : ℝ) ^ (-(d : ℝ) / 2)
          ≤ (ε ^ (-(2 : ℝ) / (d : ℝ))) ^ (-(d : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hε_pos _) hge
              (by have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
                  linarith)
        _ = ε := by
            rw [← Real.rpow_mul hε_pos.le]
            have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
            rw [show -(2 : ℝ) / (d : ℝ) * (-(d : ℝ) / 2) = 1 by field_simp, Real.rpow_one]
    have h4b : 4 * b ^ ((1 : ℝ) / 4) / cfe ≤ η := by
      have hpow : b ^ ((1 : ℝ) / 4) ≤ cfe * η / 4 := by
        calc b ^ ((1 : ℝ) / 4)
            ≤ ((cfe * η / 4) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow hb_pos.le (hb_le.trans (min_le_right _ _)) (by norm_num)
          _ = cfe * η / 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [div_le_iff₀ hcfe_pos]; linarith
    set a : ℝ := 2 * (2 * b ^ ((1 : ℝ) / 4)) / cfe
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have ha_le_η : a ≤ η := by
      have : 2 * (2 * b ^ ((1 : ℝ) / 4)) = 4 * b ^ ((1 : ℝ) / 4) := by ring
      dsimp only [a]; rw [this]; exact h4b
    have ha_lt1 : a < 1 := lt_of_le_of_lt (ha_le_η.trans (min_le_left _ _)) (by norm_num)
    have ha_3 : 4 * (2 * b ^ ((1 : ℝ) / 4)) ≤ cfe ^ 2 := by
      have hle_m : η ≤ a_max / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hle_c : a_max ≤ cfe / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have : a ≤ cfe / 4 := by linarith
      dsimp only [a] at this
      have := (div_le_iff₀ hcfe_pos).mp this; nlinarith
    have ha_2 : a ^ ((1 : ℝ) / 4) ≤ L3 / Real.log (1 / a) := by
      have hlog_pos : 0 < Real.log (1 / a) := Real.log_pos ((one_lt_div ha_pos).mpr ha_lt1)
      have hlog_le : Real.log (1 / a) ≤ 8 * (1 / a) ^ ((1 : ℝ) / 8) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (show 0 < 1 / a by positivity) (1 / 8 : ℝ))
        rw [Real.log_rpow (by positivity)] at h1; linarith
      rw [le_div_iff₀ hlog_pos]
      calc a ^ ((1 : ℝ) / 4) * Real.log (1 / a)
          ≤ a ^ ((1 : ℝ) / 4) * (8 * (1 / a) ^ ((1 : ℝ) / 8)) := by gcongr
        _ = 8 * a ^ ((1 : ℝ) / 8) := by
            rw [show (1 / a : ℝ) = a⁻¹ by ring, Real.inv_rpow ha_pos.le, ← Real.rpow_neg ha_pos.le,
                mul_left_comm, ← Real.rpow_add ha_pos]; norm_num
        _ ≤ 8 * (((L3 / 8) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8)) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha_pos.le ?_ (by norm_num)) (by norm_num)
            exact ha_le_η.trans ((min_le_right _ _).trans (min_le_right _ _))
        _ = L3 := by
            rw [← Real.rpow_natCast (L3 / 8) 8, ← Real.rpow_mul (by positivity)]
            norm_num; ring
    refine ⟨hb_le.trans (min_le_left _ _), ha_lt1, ?_, ha_3⟩
    rw [show cfe / (2 * (2 * b ^ ((1 : ℝ) / 4))) = 1 / a by dsimp only [a]; field_simp]
    exact ha_2
  obtain ⟨k₀, hk₀_ge4, hk₀_cond⟩ := hk0_exists
  -- Step inequality for `hInf`: `hInf d k t q ≥ c_step * log k * ∫ s in t..p_b, hInf d (2*k) s q`.
  let c_step : ℝ := c_lvl * (theta d p_a q / 2)
  have hcstep_pos : 0 < c_step := by positivity
  have hstep_inf : ∀ (k : ℕ) (t : ℝ), k₀ ≤ k → t ∈ Set.Icc p_a p_b →
      c_step * Real.log (k : ℝ) * (∫ s in t..p_b, hInf d (2 * k) s q) ≤ hInf d k t q := by
    intro k t hk ht
    have hk_ge4 : 4 ≤ k := hk₀_ge4.trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    by_cases htb : t = p_b
    · subst htb; simp [hInf_nonneg d k hpb0.le hpb1.le hq0]
    have htb_lt : t < p_b := lt_of_le_of_ne ht.2 htb
    have ht0 : 0 < t := lt_of_lt_of_le hpa0 ht.1
    -- Show `∀ ε ∈ (0, 1), ∀ δ ∈ (0, p_b - t), ...`, then send `δ, ε → 0`.
    have happrox : ∀ (δ ε : ℝ), 0 < δ → δ < p_b - t → 0 < ε → ε < theta d p_a q / 2 →
        c_lvl * Real.log (k : ℝ) * (theta d p_a q / 2 - ε) *
          ((∫ s in (t + δ)..p_b, hInf d (2 * k) s q) - ε) -
          c_lvl * Real.log (k : ℝ) * ε - 2 * ε ≤ hInf d k t q - hInf d k p_b q := by
      intro δ ε hδ hδ_lt hε hε_lt
      have htd_lt : t + δ < p_b := by linarith
      -- Choose `M₁` large enough for `∫_{(t+δ)..p_b} hBox (2*k) (M/2) ≥ ∫ hInf (2*k) - ε`.
      obtain ⟨M₁, _, hM₁_int⟩ := exists_M_integral_hBox_ge_hInf_sub hq
        (lt_of_lt_of_le ht0 (by linarith)) htd_lt.le hpb1 hε
      -- Choose `M₂` large enough for `wiredBoxArmProb k M₂ p_b ≤ 1 - hInf k p_b + ε`.
      obtain ⟨M₂, hkM₂, hM₂_b⟩ := exists_M_hBox_ge_hInf_sub' hpb0 hpb1 hq hε
      let M : ℕ := max (4 * k) (max (2 * M₁) M₂)
      have hM_4k : 4 * k ≤ M := le_max_left _ _
      have hM2_ge : M₁ ≤ M / 2 := by have : 2 * M₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _); omega
      have hM_ge_M2 : M₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      have hkM : k ≤ M := by omega
      have hM2_ge_2k : 2 * k ≤ M / 2 := by omega
      -- Choose `S ≥ 3` huge so `2 * E_2M * disc(S)` has tiny value at `a' ∈ [t, t + δ]` and tiny integral on `[a', p_b]`.
      let C_d : ℝ := (d : ℝ) * (d : ℝ) * (3 : ℝ) ^ (d - 1) * Real.log q * (2 : ℝ) ^ d + 1
      let E_2M : ℝ := 2 * ((inducedEdges (Box d (2 * M))).card : ℝ) + 1
      have hE_2M_pos : 0 < E_2M := by positivity
      let η_err : ℝ := min ε (theta d p_a q / 4)
      have hη_pos : 0 < η_err := lt_min hε (by positivity)
      let S : ℕ := max 3 (Nat.ceil (2 * E_2M * C_d / (min (δ / 2) 1 * η_err)))
      have hS3 : 3 ≤ S := le_max_left _ _
      have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
      let L : ℕ := 2 * M + S
      have hML : M ≤ L := by omega
      have h2ML : 2 * M ≤ L := by omega
      have hM2L : M / 2 ≤ L := by omega
      have hdisc_int_S : ∀ u v : ℝ, 0 < u → u ≤ v → v < 1 →
          (∫ s in u..v, disc hd S s q) ≤ C_d / (S : ℝ) := by
        intro u v hu0 huv hv1
        refine (fk_integrated_disc_bound hd hS3 hq hu0 huv hv1).trans ?_
        have hnum : (2 * (S : ℝ) + 1) ^ (d - 1) ≤ (3 * (S : ℝ)) ^ (d - 1) := by
          have : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
          exact pow_le_pow_left₀ (by positivity) (by linarith) _
        have hhalf : ((S : ℝ) / 2) ^ d ≤ (2 * ((S / 3 : ℕ) : ℝ) + 1) ^ d := by
          have h1 : S ≤ 4 * (S / 3) + 2 := by omega
          have h2 : (S : ℝ) ≤ 4 * ((S / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h1
          exact pow_le_pow_left₀ (by positivity) (by linarith) d
        have hpow_S : (S : ℝ) ^ (d - 1) / (S : ℝ) ^ d = 1 / (S : ℝ) := by
          have : (S : ℝ) ^ d = (S : ℝ) ^ (d - 1) * (S : ℝ) := by rw [← pow_succ, Nat.sub_add_cancel hd]
          rw [this]; field_simp
        have hlog : 0 ≤ Real.log q := Real.log_nonneg hq
        calc ((d : ℝ) * (d : ℝ) * (2 * (S : ℝ) + 1) ^ (d - 1) * Real.log q) /
                (2 * (2 * ((S / 3 : ℕ) : ℝ) + 1) ^ d)
            ≤ ((d : ℝ) * (d : ℝ) * (3 * (S : ℝ)) ^ (d - 1) * Real.log q) /
                (2 * ((S : ℝ) / 2) ^ d) := by gcongr
          _ = ((d : ℝ) * (d : ℝ) * (3 : ℝ) ^ (d - 1) * Real.log q * (2 : ℝ) ^ d / 2) *
                ((S : ℝ) ^ (d - 1) / (S : ℝ) ^ d) := by rw [mul_pow, div_pow]; field_simp
          _ = ((d : ℝ) * (d : ℝ) * (3 : ℝ) ^ (d - 1) * Real.log q * (2 : ℝ) ^ d / 2) / (S : ℝ) := by
              rw [hpow_S]; ring
          _ ≤ C_d / (S : ℝ) := by
              gcongr; dsimp only [C_d]
              have : 0 ≤ (d : ℝ) * (d : ℝ) * (3 : ℝ) ^ (d - 1) * Real.log q * (2 : ℝ) ^ d := by positivity
              linarith
      have hdisc_small_S : E_2M * (C_d / (S : ℝ)) ≤ min (δ / 2) 1 * η_err / 2 := by
        have h1 : 2 * E_2M * C_d / (min (δ / 2) 1 * η_err) ≤ (S : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _))
        have hden : 0 < min (δ / 2) 1 * η_err := by positivity
        have h2 := (div_le_iff₀ hden).mp h1
        rw [show E_2M * (C_d / (S : ℝ)) = E_2M * C_d / (S : ℝ) by ring, div_le_iff₀ hS_pos]
        linarith
      obtain ⟨a', ha', ha'_disc⟩ := exists_param_le_avg_integral (by linarith : t < t + δ)
        (continuousOn_disc hd (by omega) hq0 ht0 (by linarith) (lt_trans htd_lt hpb1))
        (hdisc_int_S t (t + δ) ht0 (by linarith) (lt_trans htd_lt hpb1))
      have ha'0 : 0 < a' := lt_of_lt_of_le ht0 ha'.1
      have ha'_lt : a' < p_b := lt_of_le_of_lt ha'.2 htd_lt
      have ha'1 : a' < 1 := lt_trans ha'_lt hpb1
      have ha'_err : E_2M * disc hd S a' q ≤ η_err := by
        have h2 : E_2M * disc hd S a' q ≤ E_2M * (C_d / (S : ℝ)) / δ := by
          have h := mul_le_mul_of_nonneg_left ha'_disc hE_2M_pos.le
          rw [show t + δ - t = δ by ring] at h
          exact h.trans_eq (by ring)
        calc E_2M * disc hd S a' q
            ≤ (min (δ / 2) 1 * η_err / 2) / δ := h2.trans (div_le_div_of_nonneg_right hdisc_small_S hδ.le)
          _ ≤ (δ / 2 * η_err / 2) / δ := by gcongr; exact min_le_left _ _
          _ = η_err / 4 := by field_simp; ring
          _ ≤ η_err := by linarith
      have hint_err : E_2M * (∫ s in a'..p_b, disc hd S s q) ≤ η_err := by
        calc E_2M * (∫ s in a'..p_b, disc hd S s q)
            ≤ E_2M * (C_d / (S : ℝ)) := mul_le_mul_of_nonneg_left (hdisc_int_S a' p_b ha'0 ha'_lt.le hpb1) hE_2M_pos.le
          _ ≤ min (δ / 2) 1 * η_err / 2 := hdisc_small_S
          _ ≤ 1 * η_err / 2 := by gcongr; exact min_le_right _ _
          _ ≤ η_err := by linarith
      -- Define torus arm event `A_0` and average `F`.
      let G := torusGraph d L
      let A_0 : Config (TorusSite d L × Fin d) → Prop :=
        fun ω => boxArmEvent hkM (torusRestrictBox hML ω)
      let Bk := Box d k
      let zShift (z : {w : Site d // w ∈ Bk}) : TorusSite d L := fun j =>
        ⟨((-z.1 j + (2 * L + 1 : ℤ)) % (2 * L + 1 : ℤ)).toNat, by
          have := Int.emod_lt_of_pos (-z.1 j + (2 * L + 1 : ℤ)) (by omega : (0 : ℤ) < 2 * L + 1)
          have := Int.emod_nonneg (-z.1 j + (2 * L + 1 : ℤ)) (by omega : (2 * L + 1 : ℤ) ≠ 0)
          omega⟩
      let A_z (z : {w : Site d // w ∈ Bk}) : Config (TorusSite d L × Fin d) → Prop :=
        fun ω => A_0 ((torusShiftIso d L (zShift z)).pushCfg ω)
      let F (ω : Config (TorusSite d L × Fin d)) : ℝ :=
        (Bk.card : ℝ)⁻¹ * ∑ z ∈ Bk.attach, if A_z z ω then (1 : ℝ) else 0
      -- `zShift` is injective since `2k < 2L + 1`.
      have hzShift_inj : Function.Injective zShift := by
        intro z₁ z₂ hab; apply Subtype.ext; funext j
        have hj := congrArg Fin.val (congrFun hab j)
        have h1 := mem_Box_iff.mp z₁.2 j; have h2 := mem_Box_iff.mp z₂.2 j
        have hm1 : ((-z₁.1 j + (2 * L + 1 : ℤ)) % (2 * L + 1 : ℤ)).toNat =
            if 0 < -z₁.1 j then (-z₁.1 j).toNat else if z₁.1 j = 0 then 0 else (2 * L + 1 - (z₁.1 j).toNat) := by
          split_ifs with ha hb
          · rw [show -z₁.1 j + (2 * L + 1 : ℤ) = (-z₁.1 j) + (2 * L + 1) * 1 by ring,
              Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          · rw [hb]; simp
          · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
        have hm2 : ((-z₂.1 j + (2 * L + 1 : ℤ)) % (2 * L + 1 : ℤ)).toNat =
            if 0 < -z₂.1 j then (-z₂.1 j).toNat else if z₂.1 j = 0 then 0 else (2 * L + 1 - (z₂.1 j).toNat) := by
          split_ifs with ha hb
          · rw [show -z₂.1 j + (2 * L + 1 : ℤ) = (-z₂.1 j) + (2 * L + 1) * 1 by ring,
              Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          · rw [hb]; simp
          · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
        dsimp only [zShift] at hj; rw [hm1, hm2] at hj
        split_ifs at hj <;> omega
      -- Sharp threshold pointwise on `[a', p_b]`.
      let f0 : Config (TorusSite d L × Fin d) → ℝ := fun ω => if A_0 ω then 1 else 0
      have hf0_inc : IsIncreasing f0 := fun ω₁ ω₂ hle => by
        dsimp only [f0, A_0]; by_cases h1 : boxArmEvent hkM (torusRestrictBox hML ω₁)
        · have h2 : boxArmEvent hkM (torusRestrictBox hML ω₂) :=
            boxArmEvent_inc hkM _ _ (fun e he => hle _ he) h1
          rw [if_pos h1, if_pos h2]
        · rw [if_neg h1]; split_ifs <;> norm_num
      have hsharp_pt : ∀ s ∈ Set.Icc a' p_b,
          c_lvl * Real.log (k : ℝ) *
            (G.fkEventProb freePartition s q (fun ω => F ω = 0) *
             G.fkEventProb freePartition s q (fun ω => F ω = 1)) ≤
          ∑ e : TorusSite d L × Fin d,
            G.fkCov freePartition s q f0 (fun ω => if ω e = true then 1 else 0) := by
        intro s hs
        have hs_ab : s ∈ Set.Icc p_a p_b := ⟨ht.1.trans (ha'.1.trans hs.1), hs.2⟩
        have hs0 : 0 < s := lt_of_lt_of_le hpa0 hs_ab.1
        have hs1 : s < 1 := lt_of_le_of_lt hs_ab.2 hpb1
        have hF_inc : IsIncreasing F := fun ω₁ ω₂ hle => by
          dsimp only [F]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
          by_cases h1 : A_z z ω₁
          · have h2 : A_z z ω₂ := boxArmEvent_inc hkM _ _ (fun e he => hle _ he) h1
            rw [if_pos h1, if_pos h2]
          · rw [if_neg h1]; split_ifs <;> norm_num
        have hBk_pos : (0 : ℝ) < (Bk.card : ℝ) := by exact_mod_cast (show 0 < Bk.card by rw [card_Box]; positivity)
        have hF_bounds : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1 := fun ω => by
          dsimp only [F]; constructor
          · exact mul_nonneg (inv_nonneg.mpr hBk_pos.le) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          · calc (Bk.card : ℝ)⁻¹ * ∑ z ∈ Bk.attach, (if A_z z ω then (1 : ℝ) else 0)
                ≤ (Bk.card : ℝ)⁻¹ * ∑ _z ∈ Bk.attach, (1 : ℝ) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num) (by positivity)
              _ = 1 := by simp [Finset.card_attach, hBk_pos.ne']
        let sumCov : ℝ := ∑ e : TorusSite d L × Fin d,
          G.fkCov freePartition s q f0 (fun ω => if ω e = true then 1 else 0)
        have hcov_shift : ∀ (z : {w : Site d // w ∈ Bk}) (e : TorusSite d L × Fin d),
            G.fkCov freePartition s q (fun ω => if A_z z ω then 1 else 0)
              (fun ω => if ω e = true then 1 else 0) =
            G.fkCov freePartition s q f0
              (fun ω => if ω ((torusShiftIso d L (zShift z)).edgeEquiv e) = true then 1 else 0) := by
          intro z e; let iso := torusShiftIso d L (zShift z)
          unfold fkCov
          have h1 := iso.fkExpect_eq s q (fun ω => f0 ω * if ω (iso.edgeEquiv e) = true then 1 else 0)
          have h2 := iso.fkExpect_eq s q f0
          have h3 := iso.fkExpect_eq s q (fun ω => if ω (iso.edgeEquiv e) = true then 1 else 0)
          have hpush : ∀ ω, iso.pushCfg ω (iso.edgeEquiv e) = ω e := fun ω => by
            change ω (iso.edgeEquiv.symm (iso.edgeEquiv e)) = ω e; rw [iso.edgeEquiv.symm_apply_apply]
          rw [h1, h2, h3]; dsimp only [f0, A_z]
          have hA : (fun ω => if A_0 (iso.pushCfg ω) then (1 : ℝ) else 0) =
              (fun ω => f0 (iso.pushCfg ω)) := rfl
          have he' : (fun ω => if iso.pushCfg ω (iso.edgeEquiv e) = true then (1 : ℝ) else 0) =
              (fun ω => if ω e = true then (1 : ℝ) else 0) := by
            funext ω; simp [hpush]
          simp_rw [hpush]; rfl
        have hlin_cov : ∀ e : TorusSite d L × Fin d,
            G.fkCov freePartition s q F (fun ω => if ω e = true then 1 else 0) =
            (Bk.card : ℝ)⁻¹ * ∑ z ∈ Bk.attach,
              G.fkCov freePartition s q f0
                (fun ω => if ω ((torusShiftIso d L (zShift z)).edgeEquiv e) = true then 1 else 0) := by
          intro e; unfold fkCov fkExpect
          have h1 : (∑ ω, G.fkProb freePartition s q ω * (F ω * if ω e = true then 1 else 0)) =
              (Bk.card : ℝ)⁻¹ * ∑ z ∈ Bk.attach, ∑ ω,
                G.fkProb freePartition s q ω * ((if A_z z ω then 1 else 0) * if ω e = true then 1 else 0) := by
            dsimp only [F]; simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          have h2 : (∑ ω, G.fkProb freePartition s q ω * F ω) =
              (Bk.card : ℝ)⁻¹ * ∑ z ∈ Bk.attach, ∑ ω,
                G.fkProb freePartition s q ω * (if A_z z ω then 1 else 0) := by
            dsimp only [F]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          have h2' : ((Bk.card : ℝ)⁻¹ * ∑ z ∈ Bk.attach, ∑ ω, G.fkProb freePartition s q ω * (if A_z z ω then 1 else 0)) *
              (∑ ω, G.fkProb freePartition s q ω * (if ω e = true then 1 else 0)) =
              (Bk.card : ℝ)⁻¹ * ∑ z ∈ Bk.attach,
                (∑ ω, G.fkProb freePartition s q ω * (if A_z z ω then 1 else 0)) *
                (∑ ω, G.fkProb freePartition s q ω * (if ω e = true then 1 else 0)) := by
            rw [mul_assoc, Finset.sum_mul]
          rw [h1, h2, h2', ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun z _ => by
            have := hcov_shift z e; unfold fkCov fkExpect at this; exact this
        have hsum_F_eq : ∑ e : TorusSite d L × Fin d,
            G.fkCov freePartition s q F (fun ω => if ω e = true then 1 else 0) = sumCov := by
          simp_rw [hlin_cov]; rw [← Finset.mul_sum, Finset.sum_comm]
          have hper : ∀ z ∈ Bk.attach, ∑ e : TorusSite d L × Fin d,
              G.fkCov freePartition s q f0
                (fun ω => if ω ((torusShiftIso d L (zShift z)).edgeEquiv e) = true then 1 else 0) = sumCov :=
            fun z _ => Fintype.sum_equiv (torusShiftIso d L (zShift z)).edgeEquiv _ _ fun _ => rfl
          rw [Finset.sum_congr rfl hper, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
              inv_mul_cancel_left₀ hBk_pos.ne']
        by_cases hbig : (k : ℝ) ^ ((d : ℝ) / 2) < sumCov
        · have hprob_le : G.fkEventProb freePartition s q (fun ω => F ω = 0) *
              G.fkEventProb freePartition s q (fun ω => F ω = 1) ≤ 1 := by
            have h1 := G.fkEventProb_le_one freePartition hs0.le hs1.le hq0 (fun ω => F ω = 0)
            have h2 := G.fkEventProb_le_one freePartition hs0.le hs1.le hq0 (fun ω => F ω = 1)
            have hnn := G.fkEventProb_nonneg freePartition hs0.le hs1.le hq0 (fun ω => F ω = 0)
            nlinarith
          have hlog_le_pow : c_lvl * Real.log (k : ℝ) ≤ (k : ℝ) ^ ((d : ℝ) / 2) := by
            have h1 : Real.log (k : ℝ) ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / 2) := by
              have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos (1 / 2 : ℝ))
              rw [Real.log_rpow hk_pos] at this; linarith
            have h2 : (k : ℝ) ^ ((1 : ℝ) / 2) ≤ (k : ℝ) ^ ((d : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k by omega))
                (by have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                    linarith)
            have hc2 : c_lvl ≤ 1 / 2 := (min_le_right _ _).trans
              (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
                (by have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                    linarith))
            nlinarith
          exact (mul_le_of_le_one_right (by positivity) hprob_le).trans (hlog_le_pow.trans hbig.le)
        · push Not at hbig
          have hcov_nn : ∀ e : TorusSite d L × Fin d,
              0 ≤ G.fkCov freePartition s q f0 (fun ω => if ω e = true then 1 else 0) := fun e =>
            G.fk_fkg freePartition hs0.le hs1.le hq hf0_inc (fun ω₁ ω₂ hle => by
              by_cases h1 : ω₁ e = true
              · rw [ite_eq_left h1, ite_eq_left (hle e h1)]
              · rw [ite_eq_right h1]; split_ifs <;> norm_num)
          have hcov_le_b : ∀ e : TorusSite d L × Fin d,
              G.fkCov freePartition s q F (fun ω => if ω e = true then 1 else 0) ≤
              (k : ℝ) ^ (-(d : ℝ) / 2) := by
            intro e; rw [hlin_cov e]
            have hsum_le : ∑ z ∈ Bk.attach,
                G.fkCov freePartition s q f0
                  (fun ω => if ω ((torusShiftIso d L (zShift z)).edgeEquiv e) = true then 1 else 0) ≤ sumCov := by
              have hinj : Set.InjOn (fun z : {w : Site d // w ∈ Bk} => (torusShiftIso d L (zShift z)).edgeEquiv e)
                  (Bk.attach : Set _) := by
                intro z₁ _ z₂ _ heq
                have hv := congrArg Prod.fst heq
                have hsh : zShift z₁ = zShift z₂ := by
                  funext j; apply Fin.ext
                  have hj := congrArg Fin.val (congrFun hv j)
                  change ((e.1 j).val + (zShift z₁ j).val) % (2 * L + 1) =
                    ((e.1 j).val + (zShift z₂ j).val) % (2 * L + 1) at hj
                  have hm : ∀ (x a b : ℕ), x < 2 * L + 1 → a < 2 * L + 1 → b < 2 * L + 1 →
                      (x + a) % (2 * L + 1) = (x + b) % (2 * L + 1) → a = b := fun x a b hx ha hb h => by
                    by_cases h1 : x + a < 2 * L + 1 <;> by_cases h2 : x + b < 2 * L + 1
                    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
                    · rw [Nat.mod_eq_of_lt h1, show x + b = (x + b - (2 * L + 1)) + (2 * L + 1) * 1 by omega,
                          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h; omega
                    · rw [Nat.mod_eq_of_lt h2, show x + a = (x + a - (2 * L + 1)) + (2 * L + 1) * 1 by omega,
                          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h; omega
                    · rw [show x + a = (x + a - (2 * L + 1)) + (2 * L + 1) * 1 by omega,
                          show x + b = (x + b - (2 * L + 1)) + (2 * L + 1) * 1 by omega,
                          Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
                  exact hm _ _ _ (e.1 j).isLt (zShift z₁ j).isLt (zShift z₂ j).isLt hj
                exact hzShift_inj hsh
              calc _ = ∑ e' ∈ Bk.attach.image (fun z => (torusShiftIso d L (zShift z)).edgeEquiv e),
                      G.fkCov freePartition s q f0 (fun ω => if ω e' = true then 1 else 0) :=
                    (Finset.sum_image hinj).symm
                _ ≤ sumCov := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e' _ _ => hcov_nn e'
            have hBk_ge : (k : ℝ) ^ d ≤ (Bk.card : ℝ) := by
              have : k ^ d ≤ Bk.card := by rw [card_Box]; exact Nat.pow_le_pow_left (by omega) d
              exact_mod_cast this
            have hsum_nn : 0 ≤ sumCov := Finset.sum_nonneg fun e' _ => hcov_nn e'
            calc (Bk.card : ℝ)⁻¹ * _
                ≤ (Bk.card : ℝ)⁻¹ * sumCov := mul_le_mul_of_nonneg_left hsum_le (by positivity)
              _ ≤ ((k : ℝ) ^ d)⁻¹ * sumCov :=
                  mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hBk_ge) hsum_nn
              _ ≤ ((k : ℝ) ^ d)⁻¹ * (k : ℝ) ^ ((d : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_left hbig (by positivity)
              _ = (k : ℝ) ^ (-(d : ℝ) / 2) := by
                  rw [← Real.rpow_natCast (k : ℝ) d, ← Real.rpow_neg hk_pos.le, ← Real.rpow_add hk_pos]
                  congr 1; ring
          obtain ⟨hb1, ha1, ha2, ha3⟩ := hk₀_cond k hk
          let ord := (Fintype.equivFin (TorusSite d L × Fin d)).symm
          have hlvl := fk_level_set_ineq G freePartition hpa0 hs_ab.1 hs_ab.2 hpb1 hq ord le_rfl
            hF_inc hF_bounds (fun ω₁ ω₂ hEq => by
              congr 1; funext e; have := hEq (ord.symm e) (ord.symm e).isLt; simpa using this)
            (Real.rpow_pos_of_pos hk_pos _) (fun j _ => hcov_le_b (ord j)) hb1 ha1 ha2 ha3
          rw [hsum_F_eq] at hlvl
          have hlog_inv : Real.log (1 / (k : ℝ) ^ (-(d : ℝ) / 2)) = (d : ℝ) / 2 * Real.log (k : ℝ) := by
            rw [one_div, ← Real.rpow_neg hk_pos.le, neg_div, neg_neg, Real.log_rpow hk_pos]
          rw [hlog_inv] at hlvl
          have hc_le : c_lvl ≤ (cfe / (1024 * Real.log 3)) * ((d : ℝ) / 2) :=
            (min_le_left _ _).trans_eq (by ring)
          have hnn : 0 ≤ G.fkEventProb freePartition s q (fun ω => F ω = 0) *
              G.fkEventProb freePartition s q (fun ω => F ω = 1) :=
            mul_nonneg (G.fkEventProb_nonneg _ hs0.le hs1.le hq0 _) (G.fkEventProb_nonneg _ hs0.le hs1.le hq0 _)
          calc c_lvl * Real.log (k : ℝ) *
                (G.fkEventProb freePartition s q (fun ω => F ω = 0) *
                 G.fkEventProb freePartition s q (fun ω => F ω = 1))
              ≤ (cfe / (1024 * Real.log 3)) * ((d : ℝ) / 2) * Real.log (k : ℝ) *
                (G.fkEventProb freePartition s q (fun ω => F ω = 0) *
                 G.fkEventProb freePartition s q (fun ω => F ω = 1)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le hlogk_pos.le) hnn
            _ = (cfe / (1024 * Real.log 3)) * ((d : ℝ) / 2 * Real.log (k : ℝ)) *
                G.fkEventProb freePartition s q (fun ω => F ω = 0) *
                G.fkEventProb freePartition s q (fun ω => F ω = 1) := by ring
            _ ≤ sumCov := hlvl
      -- Lower bounds on `P(F = 0)` and `P(F = 1)` on `[a', p_b]`.
      have hPF0 : ∀ s ∈ Set.Icc a' p_b,
          hBox d (2 * k) (M / 2) s q ≤ G.fkEventProb freePartition s q (fun ω => F ω = 0) := by
        intro s hs
        have hs0 : 0 < s := lt_of_lt_of_le ha'0 hs.1
        have hs1 : s < 1 := lt_of_le_of_lt hs.2 hpb1
        have hno_imp : ∀ ω, ¬ boxArmEvent hM2_ge_2k (torusRestrictBox hM2L ω) → F ω = 0 := by
          intro ω hno; dsimp only [F]
          suffices h0 : ∑ z ∈ Bk.attach, (if A_z z ω then (1 : ℝ) else 0) = 0 by rw [h0, mul_zero]
          refine Finset.sum_eq_zero fun z _ => ?_
          rw [ite_eq_right]; intro hAz; apply hno
          obtain ⟨x, hxk, y, hyb, hcr⟩ := hAz
          let Bz := translateRegion (-z.1) (Box d (M / 2))
          have hBz_in_M : Bz ⊆ Box d M := fun w hw => by
            rw [mem_translateRegion_iff] at hw; refine mem_Box_iff.mpr fun j => ?_
            have hjz := mem_Box_iff.mp z.2 j; have hjw := mem_Box_iff.mp hw j
            simp only [Pi.sub_apply, Pi.neg_apply] at hjw; omega
          have hx_in_Bz : x.1 ∈ Bz := by
            rw [mem_translateRegion_iff]; refine mem_Box_iff.mpr fun j => ?_
            have hjz := mem_Box_iff.mp z.2 j; have hjx := mem_Box_iff.mp hxk j
            simp only [Pi.sub_apply, Pi.neg_apply]; omega
          have hbd_vac : ∀ w : Site d, w ∈ Bz → w ∈ innerBoundary (Box d M) → w ∈ innerBoundary Bz := by
            intro w hw hwb; exfalso
            rw [mem_innerBoundary_Box_iff] at hwb; rw [mem_translateRegion_iff] at hw
            obtain ⟨_, j, hj | hj⟩ := hwb <;>
              (have hjz := mem_Box_iff.mp z.2 j; have hjw := mem_Box_iff.mp hw j
               simp only [Pi.sub_apply, Pi.neg_apply] at hjw; omega)
          obtain ⟨q', hq'b, hq'c⟩ := arm_restrict_to_subbox hBz_in_M hx_in_Bz hbd_vac _ ⟨y, hyb, hcr⟩
          have hshift_eq : ∀ e : {e : LatticeEdge d // e ∈ inducedEdges Bz},
              torusRestrictBox hML ((torusShiftIso d L (zShift z)).pushCfg ω)
                ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBz_in_M h1', h2'⟩, hBz_in_M hd'⟩⟩ =
              torusRestrictBox hM2L ω ⟨(e.1.1 + z.1, e.1.2), by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                rw [mem_translateRegion_iff] at h1' hd'
                refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simpa using h1', h2'⟩, ?_⟩
                have hst : stepPos (e.1.1 + z.1) e.1.2 = stepPos e.1.1 e.1.2 + z.1 := by
                  funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> [subst hj; skip] <;> simp [Function.update_of_ne, *]; ring
                rw [hst]; simpa using hd'⟩ := by
            intro e
            have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1
            have hmemM2 : e.1.1 + z.1 ∈ Box d (M / 2) := by rw [mem_translateRegion_iff] at h1; simpa using h1
            have hmemM : e.1.1 ∈ Box d M := hBz_in_M h1
            dsimp only [torusRestrictBox, FinGraphIso.pushCfg]; congr 1; apply Prod.ext
            · funext j; apply Fin.ext
              have hj1 := mem_Box_iff.mp hmemM j; have hjz := mem_Box_iff.mp z.2 j
              have hj2 := mem_Box_iff.mp hmemM2 j; simp only [Pi.add_apply] at hj2 ⊢
              change ((e.1.1 j + (L : ℤ)).toNat + (2 * L + 1 - ((-z.1 j + (2 * L + 1 : ℤ)) % (2 * L + 1 : ℤ)).toNat)) % (2 * L + 1) =
                (e.1.1 j + z.1 j + (L : ℤ)).toNat
              have hm : ((-z.1 j + (2 * L + 1 : ℤ)) % (2 * L + 1 : ℤ)).toNat =
                  if 0 < -z.1 j then (-z.1 j).toNat else if z.1 j = 0 then 0 else (2 * L + 1 - (z.1 j).toNat) := by
                split_ifs with ha hb
                · rw [show -z.1 j + (2 * L + 1 : ℤ) = (-z.1 j) + (2 * L + 1) * 1 by ring,
                    Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
                · rw [hb]; simp
                · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
              rw [hm]; split_ifs with ha hb
              · rw [show (e.1.1 j + (L : ℤ)).toNat + (2 * L + 1 - (-z.1 j).toNat) =
                    (e.1.1 j + z.1 j + (L : ℤ)).toNat + (2 * L + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · rw [hb]; simp only [add_zero, tsub_zero, Nat.add_mod_right]; rw [Nat.mod_eq_of_lt (by omega)]
              · rw [show (e.1.1 j + (L : ℤ)).toNat + (2 * L + 1 - (2 * L + 1 - (z.1 j).toNat)) =
                    (e.1.1 j + z.1 j + (L : ℤ)).toNat by omega, Nat.mod_eq_of_lt (by omega)]
            · rfl
          refine ⟨⟨x.1 + z.1, by have := mem_translateRegion_iff.mp hx_in_Bz; simpa using this⟩,
            mem_Box_iff.mpr fun j => by have := mem_Box_iff.mp hxk j; have := mem_Box_iff.mp z.2 j; simp only [Pi.add_apply]; omega,
            ⟨q'.1 + z.1, by have := mem_translateRegion_iff.mp (Finset.mem_filter.mp hq'b).1; simpa using this⟩,
            by rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hq'b; simpa using hq'b, ?_⟩
          have hlift : ∀ u v : {w : Site d // w ∈ Bz},
              (regionGraph Bz).connRel freePartition
                (fun e => torusRestrictBox hML ((torusShiftIso d L (zShift z)).pushCfg ω)
                  ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBz_in_M h1', h2'⟩, hBz_in_M hd'⟩⟩)
                u v →
              (regionGraph (Box d (M / 2))).connRel freePartition (torusRestrictBox hM2L ω)
                ⟨u.1 + z.1, by have := mem_translateRegion_iff.mp u.2; simpa using this⟩
                ⟨v.1 + z.1, by have := mem_translateRegion_iff.mp v.2; simpa using this⟩ := by
            intro u v hr; induction hr with
            | rel a b hab =>
              rcases hab with rfl | ⟨e, he, hend⟩
              · exact Relation.EqvGen.refl _
              · have hfe : torusRestrictBox hM2L ω ⟨(e.1.1 + z.1, e.1.2), by
                  rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                  rw [mem_translateRegion_iff] at h1' hd'
                  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simpa using h1', h2'⟩, ?_⟩
                  have hst : stepPos (e.1.1 + z.1) e.1.2 = stepPos e.1.1 e.1.2 + z.1 := by
                    funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> [subst hj; skip] <;> simp [Function.update_of_ne, *]; ring
                  rw [hst]; simpa using hd'⟩ = true := by rw [← hshift_eq e]; exact he
                rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(e.1.1 + z.1, e.1.2), _⟩, hfe, Or.inl ⟨?_, ?_⟩⟩)
                  · exact Subtype.ext (by
                      have := congrArg (fun w : {w : Site d // w ∈ Bz} => w.1) h1
                      change e.1.1 = a.1 at this; change e.1.1 + z.1 = a.1 + z.1; rw [this])
                  · exact Subtype.ext (by
                      have := congrArg (fun w : {w : Site d // w ∈ Bz} => w.1) h2
                      change stepPos e.1.1 e.1.2 = b.1 at this; change stepPos (e.1.1 + z.1) e.1.2 = b.1 + z.1
                      rw [← this]; funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> [subst hj; skip] <;> simp [Function.update_of_ne, *]; ring)
                · refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(e.1.1 + z.1, e.1.2), _⟩, hfe, Or.inr ⟨?_, ?_⟩⟩)
                  · exact Subtype.ext (by
                      have := congrArg (fun w : {w : Site d // w ∈ Bz} => w.1) h1
                      change e.1.1 = b.1 at this; change e.1.1 + z.1 = b.1 + z.1; rw [this])
                  · exact Subtype.ext (by
                      have := congrArg (fun w : {w : Site d // w ∈ Bz} => w.1) h2
                      change stepPos e.1.1 e.1.2 = a.1 at this; change stepPos (e.1.1 + z.1) e.1.2 = a.1 + z.1
                      rw [← this]; funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> [subst hj; skip] <;> simp [Function.update_of_ne, *]; ring)
            | refl _ => exact Relation.EqvGen.refl _
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
          exact hlift ⟨x.1, hx_in_Bz⟩ q' hq'c
        have hcomp_le := torus_inc_event_le_wired hd hM2L hs0 hs1 hq (boxArmEvent hM2_ge_2k) (boxArmEvent_inc hM2_ge_2k)
        have hprob_eq : G.fkEventProb freePartition s q (fun ω => ¬ boxArmEvent hM2_ge_2k (torusRestrictBox hM2L ω)) =
            1 - G.fkEventProb freePartition s q (fun ω => boxArmEvent hM2_ge_2k (torusRestrictBox hM2L ω)) := by
          have h1 := G.sum_fkProb_eq_one freePartition hs0.le hs1.le hq0
          unfold fkEventProb
          have : (∑ ω, @ite ℝ (¬ boxArmEvent hM2_ge_2k (torusRestrictBox hM2L ω)) (Classical.propDecidable _) (G.fkProb freePartition s q ω) 0) +
              (∑ ω, @ite ℝ (boxArmEvent hM2_ge_2k (torusRestrictBox hM2L ω)) (Classical.propDecidable _) (G.fkProb freePartition s q ω) 0) =
              ∑ ω, G.fkProb freePartition s q ω := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases h : boxArmEvent hM2_ge_2k (torusRestrictBox hM2L ω)
            · rw [ite_eq_right (not_not.mpr h), ite_eq_left h, zero_add]
            · rw [ite_eq_left h, ite_eq_right h, add_zero]
          linarith
        have hmono_F : G.fkEventProb freePartition s q (fun ω => ¬ boxArmEvent hM2_ge_2k (torusRestrictBox hM2L ω)) ≤
            G.fkEventProb freePartition s q (fun ω => F ω = 0) := by
          unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
          by_cases h : ¬ boxArmEvent hM2_ge_2k (torusRestrictBox hM2L ω)
          · rw [ite_eq_left h, ite_eq_left (hno_imp ω h)]
          · rw [ite_eq_right h]; split_ifs
            · exact G.fkProb_nonneg freePartition hs0.le hs1.le hq0 ω
            · rfl
        unfold hBox wiredBoxArmProb; rw [dite_eq_left hM2_ge_2k]; linarith
      have hPF1 : ∀ s ∈ Set.Icc a' p_b,
          theta d p_a q - E_2M * disc hd S s q ≤ G.fkEventProb freePartition s q (fun ω => F ω = 1) := by
        intro s hs
        have hs0 : 0 < s := lt_of_lt_of_le ha'0 hs.1
        have hs1 : s < 1 := lt_of_le_of_lt hs.2 hpb1
        let arm2M : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d (2 * M))} → Prop :=
          fun ω => ∃ y : {w : Site d // w ∈ Box d (2 * M)}, y.1 ∈ innerBoundary (Box d (2 * M)) ∧
            (regionGraph (Box d (2 * M))).connRel freePartition ω ⟨0, zero_mem_Box d (2 * M)⟩ y
        have harm_imp : ∀ ω, arm2M (torusRestrictBox h2ML ω) → F ω = 1 := by
          intro ω ⟨y, hyb, hcr⟩
          have hpos : (0 : ℝ) < (Bk.card : ℝ) := by exact_mod_cast (show 0 < Bk.card by rw [card_Box]; positivity)
          dsimp only [F]
          suffices hall : ∀ z ∈ Bk.attach, A_z z ω by
            rw [Finset.sum_congr rfl fun z hz => ite_eq_left (hall z hz)]; simp [Finset.card_attach, hpos.ne']
          intro z _
          let Bz := translateRegion z.1 (Box d M)
          have hBz_in_2M : Bz ⊆ Box d (2 * M) := fun w hw => by
            rw [mem_translateRegion_iff] at hw; refine mem_Box_iff.mpr fun j => ?_
            have hjz := mem_Box_iff.mp z.2 j; have hjw := mem_Box_iff.mp hw j
            simp only [Pi.sub_apply] at hjw; omega
          have h0_in_Bz : (0 : Site d) ∈ Bz := by
            rw [mem_translateRegion_iff]; refine mem_Box_iff.mpr fun j => ?_
            have hjz := mem_Box_iff.mp z.2 j; simp only [Pi.sub_apply, Pi.zero_apply]; omega
          have hbd_2M : ∀ w : Site d, w ∈ Bz → w ∈ innerBoundary (Box d (2 * M)) → w ∈ innerBoundary Bz := by
            intro w hw hwb; rw [mem_innerBoundary_Box_iff] at hwb
            rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff]
            rw [mem_translateRegion_iff] at hw; obtain ⟨_, j, hj | hj⟩ := hwb <;>
              (have hjz := mem_Box_iff.mp z.2 j; have hjw := mem_Box_iff.mp hw j
               simp only [Pi.sub_apply] at hjw; exact ⟨hw, j, by first | (left; omega) | (right; omega)⟩)
          obtain ⟨q', hq'b, hq'c⟩ := arm_restrict_to_subbox hBz_in_2M h0_in_Bz hbd_2M _ ⟨y, hyb, hcr⟩
          have hshift_eq : ∀ e : {e : LatticeEdge d // e ∈ inducedEdges Bz},
              torusRestrictBox h2ML ω ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBz_in_2M h1', h2'⟩, hBz_in_2M hd'⟩⟩ =
              torusRestrictBox hML ((torusShiftIso d L (zShift z)).pushCfg ω) ⟨(e.1.1 - z.1, e.1.2), by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                rw [mem_translateRegion_iff] at h1' hd'
                refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1', h2'⟩, ?_⟩
                have hst : stepPos (e.1.1 - z.1) e.1.2 = stepPos e.1.1 e.1.2 - z.1 := by
                  funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> [subst hj; skip] <;> simp [Function.update_of_ne, *]; ring
                rw [hst]; exact hd'⟩ := by
            intro e
            have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1
            have hmemM : e.1.1 - z.1 ∈ Box d M := mem_translateRegion_iff.mp h1
            have hmem2M : e.1.1 ∈ Box d (2 * M) := hBz_in_2M h1
            dsimp only [torusRestrictBox, FinGraphIso.pushCfg]; congr 1; apply Prod.ext
            · funext j; apply Fin.ext
              have hj1 := mem_Box_iff.mp hmemM j; have hjz := mem_Box_iff.mp z.2 j
              have hj2 := mem_Box_iff.mp hmem2M j; simp only [Pi.sub_apply] at hj1 ⊢
              change (e.1.1 j + (L : ℤ)).toNat =
                ((e.1.1 j - z.1 j + (L : ℤ)).toNat + (2 * L + 1 - ((-z.1 j + (2 * L + 1 : ℤ)) % (2 * L + 1 : ℤ)).toNat)) % (2 * L + 1)
              have hm : ((-z.1 j + (2 * L + 1 : ℤ)) % (2 * L + 1 : ℤ)).toNat =
                  if 0 < -z.1 j then (-z.1 j).toNat else if z.1 j = 0 then 0 else (2 * L + 1 - (z.1 j).toNat) := by
                split_ifs with ha hb
                · rw [show -z.1 j + (2 * L + 1 : ℤ) = (-z.1 j) + (2 * L + 1) * 1 by ring,
                    Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
                · rw [hb]; simp
                · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
              rw [hm]; split_ifs with ha hb
              · rw [show (e.1.1 j - z.1 j + (L : ℤ)).toNat + (2 * L + 1 - (-z.1 j).toNat) =
                    (e.1.1 j + (L : ℤ)).toNat + (2 * L + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · rw [hb]; simp only [sub_zero, tsub_zero, Nat.add_mod_right]; rw [Nat.mod_eq_of_lt (by omega)]
              · rw [show (e.1.1 j - z.1 j + (L : ℤ)).toNat + (2 * L + 1 - (2 * L + 1 - (z.1 j).toNat)) =
                    (e.1.1 j + (L : ℤ)).toNat by omega, Nat.mod_eq_of_lt (by omega)]
            · rfl
          refine ⟨⟨0 - z.1, Box_subset_Box_lat (by omega) (mem_translateRegion_iff.mp h0_in_Bz)⟩,
            mem_Box_iff.mpr fun j => by have := mem_Box_iff.mp z.2 j; simp only [Pi.sub_apply, Pi.zero_apply]; omega,
            ⟨q'.1 - z.1, mem_translateRegion_iff.mp (Finset.mem_filter.mp hq'b).1⟩,
            by rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hq'b; exact hq'b, ?_⟩
          have hlift : ∀ u v : {w : Site d // w ∈ Bz},
              (regionGraph Bz).connRel freePartition
                (fun e => torusRestrictBox h2ML ω
                  ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBz_in_2M h1', h2'⟩, hBz_in_2M hd'⟩⟩)
                u v →
              (regionGraph (Box d M)).connRel freePartition (torusRestrictBox hML ((torusShiftIso d L (zShift z)).pushCfg ω))
                ⟨u.1 - z.1, mem_translateRegion_iff.mp u.2⟩
                ⟨v.1 - z.1, mem_translateRegion_iff.mp v.2⟩ := by
            intro u v hr; induction hr with
            | rel a b hab =>
              rcases hab with rfl | ⟨e, he, hend⟩
              · exact Relation.EqvGen.refl _
              · have hfe : torusRestrictBox hML ((torusShiftIso d L (zShift z)).pushCfg ω) ⟨(e.1.1 - z.1, e.1.2), by
                  rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                  rw [mem_translateRegion_iff] at h1' hd'
                  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1', h2'⟩, ?_⟩
                  have hst : stepPos (e.1.1 - z.1) e.1.2 = stepPos e.1.1 e.1.2 - z.1 := by
                    funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> [subst hj; skip] <;> simp [Function.update_of_ne, *]; ring
                  rw [hst]; exact hd'⟩ = true := by rw [← hshift_eq e]; exact he
                rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(e.1.1 - z.1, e.1.2), _⟩, hfe, Or.inl ⟨?_, ?_⟩⟩)
                  · exact Subtype.ext (by
                      have := congrArg (fun w : {w : Site d // w ∈ Bz} => w.1) h1
                      change e.1.1 = a.1 at this; change e.1.1 - z.1 = a.1 - z.1; rw [this])
                  · exact Subtype.ext (by
                      have := congrArg (fun w : {w : Site d // w ∈ Bz} => w.1) h2
                      change stepPos e.1.1 e.1.2 = b.1 at this; change stepPos (e.1.1 - z.1) e.1.2 = b.1 - z.1
                      rw [← this]; funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> [subst hj; skip] <;> simp [Function.update_of_ne, *]; ring)
                · refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(e.1.1 - z.1, e.1.2), _⟩, hfe, Or.inr ⟨?_, ?_⟩⟩)
                  · exact Subtype.ext (by
                      have := congrArg (fun w : {w : Site d // w ∈ Bz} => w.1) h1
                      change e.1.1 = b.1 at this; change e.1.1 - z.1 = b.1 - z.1; rw [this])
                  · exact Subtype.ext (by
                      have := congrArg (fun w : {w : Site d // w ∈ Bz} => w.1) h2
                      change stepPos e.1.1 e.1.2 = a.1 at this; change stepPos (e.1.1 - z.1) e.1.2 = a.1 - z.1
                      rw [← this]; funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> [subst hj; skip] <;> simp [Function.update_of_ne, *]; ring)
            | refl _ => exact Relation.EqvGen.refl _
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
          exact hlift ⟨0, h0_in_Bz⟩ q' hq'c
        have hcmp_T := torus_any_event_diff_free_auto hd (by omega : 1 ≤ S) (by omega : 2 * M + S ≤ L) hs0 hs1 hq arm2M
        have hcmp_R := fk_region_any_event_diff_free hd (by omega : 1 ≤ S)
          (Finset.Subset.refl _) (wiredPartition (Box d (2 * M + S)))
          (fun u v hr => by
            rcases hr with rfl | ⟨hu, hv⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl ⟨hu, hv⟩)))
          hs0 hs1 hq arm2M
        have harm_mono : theta d p_a q ≤ (regionGraph (Box d (2 * M + S))).fkEventProb
            (wiredPartition (Box d (2 * M + S))) s q (fun ω => arm2M (fun e => ω ⟨e.1, by
              rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right _ _) h1', h2'⟩,
                Box_subset_Box_lat (Nat.le_add_right _ _) hd'⟩⟩)) := by
          have h1 : theta d p_a q ≤ theta d s q := theta_mono_p d hpa0.le (ht.1.trans (ha'.1.trans hs.1)) hs1.le hq
          have h2 : theta d s q ≤ wiredArmProb d (2 * M + S) s q :=
            theta_le_wiredArmProb d (2 * M + S) hs0.le hs1.le hq
          refine h1.trans (h2.trans ?_)
          unfold wiredArmProb fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
          by_cases h : ∃ y : {x : Site d // x ∈ Box d (2 * M + S)}, y.1 ∈ innerBoundary (Box d (2 * M + S)) ∧
              (regionGraph (Box d (2 * M + S))).connRel freePartition ω ⟨0, zero_mem_Box d _⟩ y
          · have hbd : ∀ w : Site d, w ∈ Box d (2 * M) → w ∈ innerBoundary (Box d (2 * M + S)) → w ∈ innerBoundary (Box d (2 * M)) := by
              intro w hw hwb; rw [mem_innerBoundary_Box_iff] at hwb ⊢; obtain ⟨_, j, hj | hj⟩ := hwb
              · exfalso; have := mem_Box_iff.mp hw j; omega
              · exfalso; have := mem_Box_iff.mp hw j; omega
            have h' := arm_restrict_to_subbox (Box_subset_Box_lat (Nat.le_add_right (2 * M) S)) (zero_mem_Box d (2 * M)) hbd ω h
            rw [ite_eq_left h, ite_eq_left h']
          · rw [ite_eq_right h]; split_ifs
            · exact (regionGraph (Box d (2 * M + S))).fkProb_nonneg _ hs0.le hs1.le hq0 ω
            · rfl
        have hF1_ge : G.fkEventProb freePartition s q (fun ω => arm2M (torusRestrictBox h2ML ω)) ≤
            G.fkEventProb freePartition s q (fun ω => F ω = 1) := by
          unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
          by_cases h : arm2M (torusRestrictBox h2ML ω)
          · rw [ite_eq_left h, ite_eq_left (harm_imp ω h)]
          · rw [ite_eq_right h]; split_ifs
            · exact G.fkProb_nonneg freePartition hs0.le hs1.le hq0 ω
            · rfl
        have hd_nn : 0 ≤ disc hd S s q := disc_nonneg hd S hs0.le hs1.le hq
        have h2e : 2 * ((inducedEdges (Box d (2 * M))).card : ℝ) * disc hd S s q ≤ E_2M * disc hd S s q := by
          dsimp only [E_2M]; nlinarith
        have hfree_le_torus : (regionGraph (Box d (2 * M + S))).fkEventProb freePartition s q
            (fun ω => arm2M (fun e => ω ⟨e.1, by
              rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right _ _) h1', h2'⟩,
                Box_subset_Box_lat (Nat.le_add_right _ _) hd'⟩⟩)) -
            ((inducedEdges (Box d (2 * M))).card : ℝ) * disc hd S s q ≤
            G.fkEventProb freePartition s q (fun ω => arm2M (torusRestrictBox h2ML ω)) := by
          have h := (abs_le.mp hcmp_T).1
          have heqT : G.fkEventProb freePartition s q (fun ω => arm2M (torusRestrictBox h2ML ω)) =
              (torusGraph d L).fkEventProb freePartition s q
                (fun ω => arm2M (fun e => ω ((torusBoxEdgeEquiv (by omega : 2 * M + S ≤ L)).symm
                  ⟨e.1, by
                    rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right (2 * M) S) h1', h2'⟩, Box_subset_Box_lat (Nat.le_add_right (2 * M) S) hd'⟩⟩).val)) := by
            unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
            have : arm2M (torusRestrictBox h2ML ω) ↔
                arm2M (fun e => ω ((torusBoxEdgeEquiv (by omega : 2 * M + S ≤ L)).symm
                  ⟨e.1, by
                    rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right (2 * M) S) h1', h2'⟩, Box_subset_Box_lat (Nat.le_add_right (2 * M) S) hd'⟩⟩).val) := by
              suffices hsuff : torusRestrictBox h2ML ω = (fun e => ω ((torusBoxEdgeEquiv (by omega : 2 * M + S ≤ L)).symm
                  ⟨e.1, by
                    rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right (2 * M) S) h1', h2'⟩, Box_subset_Box_lat (Nat.le_add_right (2 * M) S) hd'⟩⟩).val) by rw [hsuff]
              funext e; dsimp only [torusRestrictBox, torusBoxEdgeEquiv, Equiv.symm_symm]
              congr 1
            by_cases ha' : arm2M (torusRestrictBox h2ML ω)
            · rw [if_pos ha', if_pos (this.mp ha')]
            · rw [if_neg ha', if_neg (fun hx => ha' (this.mpr hx))]
          rw [heqT]; exact sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp h)
        have hwired_le_free : (regionGraph (Box d (2 * M + S))).fkEventProb
            (wiredPartition (Box d (2 * M + S))) s q (fun ω => arm2M (fun e => ω ⟨e.1, by
              rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right _ _) h1', h2'⟩,
                Box_subset_Box_lat (Nat.le_add_right _ _) hd'⟩⟩)) -
            ((inducedEdges (Box d (2 * M))).card : ℝ) * disc hd S s q ≤
            (regionGraph (Box d (2 * M + S))).fkEventProb freePartition s q (fun ω => arm2M (fun e => ω ⟨e.1, by
              rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right _ _) h1', h2'⟩,
                Box_subset_Box_lat (Nat.le_add_right _ _) hd'⟩⟩)) := by
          have h := (abs_le.mp hcmp_R).2
          exact sub_le_comm.mp h
        linarith [harm_mono, hwired_le_free, hfree_le_torus, hF1_ge, h2e]
      -- Integrate `hsharp_pt` over `[a', p_b]`.
      have hsub_Ioo : Set.uIcc a' p_b ⊆ Set.Ioo (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le ha'_lt.le]
        exact fun s hs => ⟨lt_of_lt_of_le ha'0 hs.1, lt_of_le_of_lt hs.2 hpb1⟩
      have hrusso := G.fk_russo_integrated freePartition ha'0 ha'_lt.le hpb1 hq hf0_inc
      have hE_b : G.fkExpect freePartition p_b q f0 ≤ 1 - hInf d k p_b q + ε := by
        have h1 := torus_inc_event_le_wired hd hML hpb0 hpb1 hq (boxArmEvent hkM) (boxArmEvent_inc hkM)
        have h2 := hM₂_b M hM_ge_M2
        have hprob_eq : G.fkExpect freePartition p_b q f0 =
            G.fkEventProb freePartition p_b q (fun ω => boxArmEvent hkM (torusRestrictBox hML ω)) := by
          unfold fkExpect fkEventProb; exact Finset.sum_congr rfl fun ω _ => by
            dsimp only [f0]; by_cases h : A_0 ω
            · rw [ite_eq_left h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_left h, mul_one]
            · rw [ite_eq_right h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_right h, mul_zero]
        rw [hprob_eq]; unfold hBox wiredBoxArmProb at h2; rw [dite_eq_left hkM] at h2; linarith
      have hE_a : 1 - hInf d k t q - η_err ≤ G.fkExpect freePartition a' q f0 := by
        have hcmpT := torus_any_event_diff_free_auto hd (by omega : 1 ≤ S) (by omega : M + S ≤ L) ha'0 ha'1 hq (boxArmEvent hkM)
        have hcmpR := fk_region_any_event_diff_free hd (by omega : 1 ≤ S)
          (Finset.Subset.refl _) (wiredPartition (Box d (M + S)))
          (fun u v hr => by
            rcases hr with rfl | ⟨hu, hv⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl ⟨hu, hv⟩)))
          ha'0 ha'1 hq (boxArmEvent hkM)
        have hMS_ge : wiredBoxArmProb d k (M + S) a' q ≤ (regionGraph (Box d (M + S))).fkEventProb
            (wiredPartition (Box d (M + S))) a' q (fun ω => boxArmEvent hkM (fun e => ω ⟨e.1, by
              rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right M S) h1', h2'⟩,
                Box_subset_Box_lat (Nat.le_add_right M S) hd'⟩⟩)) := by
          unfold wiredBoxArmProb; rw [dite_eq_left (by omega : k ≤ M + S)]
          unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
          by_cases h : boxArmEvent (by omega : k ≤ M + S) ω
          · obtain ⟨x, hxk, y, hyb, hcr⟩ := h
            have hbd : ∀ w : Site d, w ∈ Box d M → w ∈ innerBoundary (Box d (M + S)) → w ∈ innerBoundary (Box d M) := by
              intro w hw hwb; rw [mem_innerBoundary_Box_iff] at hwb ⊢; obtain ⟨_, j, hj | hj⟩ := hwb
              · exfalso; have := mem_Box_iff.mp hw j; omega
              · exfalso; have := mem_Box_iff.mp hw j; omega
            obtain ⟨y', hy'b, hcr'⟩ := arm_restrict_to_subbox (Box_subset_Box_lat (Nat.le_add_right M S))
              (Box_subset_Box_lat hkM hxk) hbd ω ⟨y, hyb, hcr⟩
            rw [ite_eq_left ⟨x, hxk, y, hyb, hcr⟩, ite_eq_left ⟨⟨x.1, Box_subset_Box_lat hkM hxk⟩, hxk, y', hy'b, hcr'⟩]
          · rw [ite_eq_right h]; split_ifs
            · exact (regionGraph (Box d (M + S))).fkProb_nonneg _ ha'0.le ha'1.le hq0 ω
            · rfl
        have h1_inf : 1 - hInf d k t q ≤ wiredBoxArmProb d k (M + S) a' q := by
          have h1 := hBox_le_hInf (d := d) (by omega : k ≤ M + S) ha'0.le ha'1.le hq0
          have h2 := hInf_anti_p d k ht0.le ha'.1 ha'1.le hq
          unfold hBox at h1; linarith
        have hE_le : 2 * ((inducedEdges (Box d M)).card : ℝ) * disc hd S a' q ≤ E_2M * disc hd S a' q := by
          have hsub_e : ((inducedEdges (Box d M)).card : ℝ) ≤ ((inducedEdges (Box d (2 * M))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (show inducedEdges (Box d M) ⊆ inducedEdges (Box d (2 * M)) by
              intro e he; rcases Finset.mem_filter.mp he with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (by omega) h1', h2'⟩,
                Box_subset_Box_lat (by omega) hd'⟩)
          have hd_nn := disc_nonneg hd S ha'0.le ha'1.le hq
          dsimp only [E_2M]; nlinarith
        have hprob_eq : G.fkExpect freePartition a' q f0 =
            G.fkEventProb freePartition a' q (fun ω => boxArmEvent hkM (torusRestrictBox hML ω)) := by
          unfold fkExpect fkEventProb; exact Finset.sum_congr rfl fun ω _ => by
            dsimp only [f0]; by_cases h : A_0 ω
            · rw [ite_eq_left h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_left h, mul_one]
            · rw [ite_eq_right h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_right h, mul_zero]
        have hcmp_diff : (regionGraph (Box d (M + S))).fkEventProb
            (wiredPartition (Box d (M + S))) a' q (fun ω => boxArmEvent hkM (fun e => ω ⟨e.1, by
              rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right M S) h1', h2'⟩,
                Box_subset_Box_lat (Nat.le_add_right M S) hd'⟩⟩)) -
            2 * ((inducedEdges (Box d M)).card : ℝ) * disc hd S a' q ≤
            G.fkEventProb freePartition a' q (fun ω => boxArmEvent hkM (torusRestrictBox hML ω)) := by
          have hT := (abs_le.mp hcmpT).1; have hR := (abs_le.mp hcmpR).2
          have hT' : (regionGraph (Box d (M + S))).fkEventProb freePartition a' q
              (fun ω => boxArmEvent hkM (fun e => ω ⟨e.1, by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right M S) h1', h2'⟩,
                  Box_subset_Box_lat (Nat.le_add_right M S) hd'⟩⟩)) -
              ((inducedEdges (Box d M)).card : ℝ) * disc hd S a' q ≤
              G.fkEventProb freePartition a' q (fun ω => boxArmEvent hkM (torusRestrictBox hML ω)) := by
            have heqT : G.fkEventProb freePartition a' q (fun ω => boxArmEvent hkM (torusRestrictBox hML ω)) =
                (torusGraph d L).fkEventProb freePartition a' q
                  (fun ω => boxArmEvent hkM (fun e => ω ((torusBoxEdgeEquiv (by omega : M + S ≤ L)).symm
                    ⟨e.1, by
                      rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right M S) h1', h2'⟩, Box_subset_Box_lat (Nat.le_add_right M S) hd'⟩⟩).val)) := by
              unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
              have : boxArmEvent hkM (torusRestrictBox hML ω) ↔
                  boxArmEvent hkM (fun e => ω ((torusBoxEdgeEquiv (by omega : M + S ≤ L)).symm
                    ⟨e.1, by
                      rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right M S) h1', h2'⟩, Box_subset_Box_lat (Nat.le_add_right M S) hd'⟩⟩).val) := by
                have hsuff : torusRestrictBox hML ω = (fun e => ω ((torusBoxEdgeEquiv (by omega : M + S ≤ L)).symm
                    ⟨e.1, by
                      rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right M S) h1', h2'⟩, Box_subset_Box_lat (Nat.le_add_right M S) hd'⟩⟩).val) := by
                  funext e; dsimp only [torusRestrictBox, torusBoxEdgeEquiv, Equiv.symm_symm]
                  congr 1
                rw [hsuff]
              by_cases ha : boxArmEvent hkM (torusRestrictBox hML ω)
              · rw [if_pos ha, if_pos (this.mp ha)]
              · rw [if_neg ha, if_neg (fun hx => ha (this.mpr hx))]
            rw [heqT]; exact sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp hT)
          have hR' : (regionGraph (Box d (M + S))).fkEventProb
              (wiredPartition (Box d (M + S))) a' q (fun ω => boxArmEvent hkM (fun e => ω ⟨e.1, by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right M S) h1', h2'⟩,
                  Box_subset_Box_lat (Nat.le_add_right M S) hd'⟩⟩)) -
              ((inducedEdges (Box d M)).card : ℝ) * disc hd S a' q ≤
              (regionGraph (Box d (M + S))).fkEventProb freePartition a' q
                (fun ω => boxArmEvent hkM (fun e => ω ⟨e.1, by
                  rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right M S) h1', h2'⟩,
                    Box_subset_Box_lat (Nat.le_add_right M S) hd'⟩⟩)) :=
            sub_le_comm.mp hR
          calc _ = ((regionGraph (Box d (M + S))).fkEventProb
                  (wiredPartition (Box d (M + S))) a' q (fun ω => boxArmEvent hkM (fun e => ω ⟨e.1, by
                    rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right M S) h1', h2'⟩,
                      Box_subset_Box_lat (Nat.le_add_right M S) hd'⟩⟩)) -
                ((inducedEdges (Box d M)).card : ℝ) * disc hd S a' q) -
                ((inducedEdges (Box d M)).card : ℝ) * disc hd S a' q := by ring
            _ ≤ (regionGraph (Box d (M + S))).fkEventProb freePartition a' q
                (fun ω => boxArmEvent hkM (fun e => ω ⟨e.1, by
                  rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right M S) h1', h2'⟩,
                    Box_subset_Box_lat (Nat.le_add_right M S) hd'⟩⟩)) -
                ((inducedEdges (Box d M)).card : ℝ) * disc hd S a' q := sub_le_sub_right hR' _
            _ ≤ G.fkEventProb freePartition a' q (fun ω => boxArmEvent hkM (torusRestrictBox hML ω)) := hT'
        rw [hprob_eq]; linarith [h1_inf, hMS_ge, hcmp_diff, hE_le, ha'_err]
      -- Lower-bound the integral of `c_lvl * log k * P(F=0) * P(F=1)` over `[a', p_b]`.
      have hcont_cov : ContinuousOn (fun s => ∑ e : TorusSite d L × Fin d,
          G.fkCov freePartition s q f0 (fun ω => if ω e = true then 1 else 0)) (Set.uIcc a' p_b) := by
        have hsum : ∀ u : Finset (TorusSite d L × Fin d), ContinuousOn (fun s => ∑ e ∈ u,
            G.fkCov freePartition s q f0 (fun ω => if ω e = true then 1 else 0)) (Set.uIcc a' p_b) := by
          intro u; induction u using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | @insert e u he ih =>
            simp_rw [Finset.sum_insert he]
            exact ((((G.continuousOn_fkExpect freePartition hq0 _).mono hsub_Ioo).sub
              (((G.continuousOn_fkExpect freePartition hq0 _).mono hsub_Ioo).mul
                ((G.continuousOn_fkExpect freePartition hq0 _).mono hsub_Ioo)))).add ih
        exact hsum Finset.univ
      have hcont_disc := (continuousOn_disc hd (by omega : 1 ≤ S) hq0 ha'0 ha'_lt.le hpb1)
      have hcont_lhs : ContinuousOn (fun s => c_lvl * Real.log (k : ℝ) *
          (hBox d (2 * k) (M / 2) s q * (theta d p_a q - E_2M * disc hd S s q))) (Set.uIcc a' p_b) := by
        rw [Set.uIcc_of_le ha'_lt.le]
        exact continuousOn_const.mul ((hBox_continuousOn d (2 * k) (M / 2) hM2_ge_2k hq0 ha'0 hpb1).mul
          (continuousOn_const.sub (continuousOn_const.mul hcont_disc)))
      have hint_main := intervalIntegral.integral_mono_on (μ := volume) ha'_lt.le
        hcont_lhs.intervalIntegrable hcont_cov.intervalIntegrable fun s hs => by
          have hs0 : 0 < s := lt_of_lt_of_le ha'0 hs.1
          have hs1 : s < 1 := lt_of_le_of_lt hs.2 hpb1
          refine le_trans ?_ (hsharp_pt s hs)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h0 := hPF0 s hs; have h1 := hPF1 s hs
          have hb_nn := hBox_nonneg d (2 * k) (M / 2) hs0.le hs1.le hq0
          have hF1_nn := G.fkEventProb_nonneg freePartition hs0.le hs1.le hq0 (fun ω => F ω = 1)
          by_cases hpos : 0 ≤ theta d p_a q - E_2M * disc hd S s q
          · exact mul_le_mul h0 (h1) hpos (h0.trans' hb_nn)
          · exact (mul_nonpos_of_nonneg_of_nonpos hb_nn (le_of_not_ge hpos)).trans
              (mul_nonneg (G.fkEventProb_nonneg _ hs0.le hs1.le hq0 _) hF1_nn)
      -- Split `hBox * (θ - E_2M * disc) ≥ hBox * θ - E_2M * disc`.
      have hsplit_int : theta d p_a q * (∫ s in a'..p_b, hBox d (2 * k) (M / 2) s q) -
          E_2M * (∫ s in a'..p_b, disc hd S s q) ≤
          ∫ s in a'..p_b, hBox d (2 * k) (M / 2) s q * (theta d p_a q - E_2M * disc hd S s q) := by
        have hcB : ContinuousOn (fun s => hBox d (2 * k) (M / 2) s q) (Set.uIcc a' p_b) := by
          rw [Set.uIcc_of_le ha'_lt.le]; exact hBox_continuousOn d (2 * k) (M / 2) hM2_ge_2k hq0 ha'0 hpb1
        have hcD : ContinuousOn (fun s => disc hd S s q) (Set.uIcc a' p_b) := by
          rw [Set.uIcc_of_le ha'_lt.le]; exact hcont_disc
        calc _ = ∫ s in a'..p_b, (theta d p_a q * hBox d (2 * k) (M / 2) s q - E_2M * disc hd S s q) := by
              rw [intervalIntegral.integral_sub (μ := volume) (hcB.intervalIntegrable.const_mul _) (hcD.intervalIntegrable.const_mul _),
                  intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          _ ≤ _ := intervalIntegral.integral_mono_on (μ := volume) ha'_lt.le
              ((hcB.intervalIntegrable.const_mul _).sub (hcD.intervalIntegrable.const_mul _))
              ((hcB.mul (continuousOn_const.sub (continuousOn_const.mul hcD))).intervalIntegrable)
              fun s hs => by
                have hb1 := hBox_le_one d (2 * k) (M / 2) (ha'0.le.trans hs.1) (hs.2.trans hpb1.le) hq0
                have hd0 := disc_nonneg hd S (ha'0.le.trans hs.1) (hs.2.trans hpb1.le) hq
                have hmul_nn : 0 ≤ E_2M * disc hd S s q := mul_nonneg hE_2M_pos.le hd0
                have hle_mul : hBox d (2 * k) (M / 2) s q * (E_2M * disc hd S s q) ≤ E_2M * disc hd S s q :=
                  mul_le_of_le_one_left hmul_nn hb1
                calc theta d p_a q * hBox d (2 * k) (M / 2) s q - E_2M * disc hd S s q
                    ≤ theta d p_a q * hBox d (2 * k) (M / 2) s q -
                        hBox d (2 * k) (M / 2) s q * (E_2M * disc hd S s q) := sub_le_sub_left hle_mul _
                  _ = hBox d (2 * k) (M / 2) s q * (theta d p_a q - E_2M * disc hd S s q) := by ring
      have hB_ge : (∫ s in (t + δ)..p_b, hInf d (2 * k) s q) - ε ≤
          ∫ s in a'..p_b, hBox d (2 * k) (M / 2) s q := by
        have hsub_le : (∫ s in (t + δ)..p_b, hBox d (2 * k) (M / 2) s q) ≤
            ∫ s in a'..p_b, hBox d (2 * k) (M / 2) s q := by
          have hc1 : ContinuousOn (fun s => hBox d (2 * k) (M / 2) s q) (Set.uIcc a' (t + δ)) := by
            rw [Set.uIcc_of_le ha'.2]; exact (hBox_continuousOn d (2 * k) (M / 2) hM2_ge_2k hq0 ha'0 hpb1).mono
              (Set.Icc_subset_Icc le_rfl htd_lt.le)
          have hc2 : ContinuousOn (fun s => hBox d (2 * k) (M / 2) s q) (Set.uIcc (t + δ) p_b) := by
            rw [Set.uIcc_of_le htd_lt.le]; exact (hBox_continuousOn d (2 * k) (M / 2) hM2_ge_2k hq0 ha'0 hpb1).mono
              (Set.Icc_subset_Icc ha'.2 le_rfl)
          have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume) hc1.intervalIntegrable hc2.intervalIntegrable
          have hnn : 0 ≤ ∫ s in a'..(t + δ), hBox d (2 * k) (M / 2) s q :=
            intervalIntegral.integral_nonneg (μ := volume) ha'.2 fun s hs =>
              hBox_nonneg d (2 * k) (M / 2) (ha'0.le.trans hs.1) (hs.2.trans (htd_lt.le.trans hpb1.le)) hq0
          rw [← hadj]; exact le_add_of_nonneg_left hnn
        exact (hM₁_int (M / 2) hM2_ge).trans hsub_le
      rw [intervalIntegral.integral_const_mul] at hint_main
      have hfin : c_lvl * Real.log (k : ℝ) *
          (∫ s in a'..p_b, hBox d (2 * k) (M / 2) s q * (theta d p_a q - E_2M * disc hd S s q)) ≤
          hInf d k t q - hInf d k p_b q + 2 * ε := by
        have hηε : η_err ≤ ε := min_le_left _ _
        have hdiff_nn : 0 ≤ hInf d k t q - hInf d k p_b q + 2 * ε := by
          have := hInf_anti_p d k ht0.le ht.2 hpb1.le hq
          linarith
        have hE_diff : G.fkExpect freePartition p_b q f0 - G.fkExpect freePartition a' q f0 ≤
            hInf d k t q - hInf d k p_b q + 2 * ε := by linarith [hE_b, hE_a, hηε]
        calc _ ≤ ∫ s in a'..p_b, ∑ e : TorusSite d L × Fin d,
                G.fkCov freePartition s q f0 (fun ω => if ω e = true then 1 else 0) := hint_main
          _ ≤ (1 / 4 : ℝ) * (G.fkExpect freePartition p_b q f0 - G.fkExpect freePartition a' q f0) := hrusso
          _ ≤ (1 / 4 : ℝ) * (hInf d k t q - hInf d k p_b q + 2 * ε) := by linarith
          _ ≤ hInf d k t q - hInf d k p_b q + 2 * ε := by linarith
      have hθ_ge : theta d p_a q / 2 - ε ≤ theta d p_a q := by linarith
      have hη_le_ε : η_err ≤ ε := min_le_left _ _
      have hcL_nn : 0 ≤ c_lvl * Real.log (k : ℝ) := by positivity
      have hθe_nn : 0 ≤ theta d p_a q / 2 - ε := by linarith
      have hstep1 : c_lvl * Real.log (k : ℝ) *
          (theta d p_a q * (∫ s in a'..p_b, hBox d (2 * k) (M / 2) s q) -
           E_2M * (∫ s in a'..p_b, disc hd S s q)) ≤ hInf d k t q - hInf d k p_b q + 2 * ε := by
        calc _ ≤ c_lvl * Real.log (k : ℝ) *
              (∫ s in a'..p_b, hBox d (2 * k) (M / 2) s q * (theta d p_a q - E_2M * disc hd S s q)) :=
              mul_le_mul_of_nonneg_left hsplit_int hcL_nn
          _ ≤ hInf d k t q - hInf d k p_b q + 2 * ε := hfin
      have hB_nn : 0 ≤ ∫ s in a'..p_b, hBox d (2 * k) (M / 2) s q :=
        intervalIntegral.integral_nonneg ha'_lt.le fun s hs =>
          hBox_nonneg d (2 * k) (M / 2) (ha'0.le.trans hs.1) (hs.2.trans hpb1.le) hq0
      have hstep2 : (theta d p_a q / 2 - ε) * ((∫ s in (t + δ)..p_b, hInf d (2 * k) s q) - ε) ≤
          theta d p_a q * (∫ s in a'..p_b, hBox d (2 * k) (M / 2) s q) :=
        calc _ ≤ (theta d p_a q / 2 - ε) * (∫ s in a'..p_b, hBox d (2 * k) (M / 2) s q) :=
              mul_le_mul_of_nonneg_left hB_ge hθe_nn
          _ ≤ theta d p_a q * (∫ s in a'..p_b, hBox d (2 * k) (M / 2) s q) :=
              mul_le_mul_of_nonneg_right hθ_ge hB_nn
      have hstep3 := mul_le_mul_of_nonneg_left (sub_le_sub hstep2 (hint_err.trans hη_le_ε)) hcL_nn
      linarith [hstep1, hstep3]
    -- Take `δ → 0` and `ε → 0`: since `0 ≤ hInf ≤ 1`, `∫ t..(t+δ) hInf ≤ δ`.
    have hsplit_δ : ∀ δ : ℝ, 0 < δ → δ < p_b - t →
        (∫ s in t..p_b, hInf d (2 * k) s q) - δ ≤ ∫ s in (t + δ)..p_b, hInf d (2 * k) s q := by
      intro δ hδ hδ_lt
      have hanti : AntitoneOn (fun s => hInf d (2 * k) s q) (Set.Icc t p_b) :=
        fun s hs u hu hsu => hInf_anti_p d (2 * k) (ht0.le.trans hs.1) hsu (hu.2.trans hpb1.le) hq
      have hi1 : IntervalIntegrable (fun s => hInf d (2 * k) s q) volume t (t + δ) :=
        (hanti.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
      have hi2 : IntervalIntegrable (fun s => hInf d (2 * k) s q) volume (t + δ) p_b :=
        (hanti.mono (by rw [Set.uIcc_of_le (by linarith : t + δ ≤ p_b)]; exact Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
      have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hbd : (∫ s in t..(t + δ), hInf d (2 * k) s q) ≤ δ := by
        calc _ ≤ ∫ _s in t..(t + δ), (1 : ℝ) :=
              intervalIntegral.integral_mono_on (μ := volume) (by linarith) hi1 intervalIntegrable_const
                fun s hs => hInf_le_one d (2 * k) (ht0.le.trans hs.1) (hs.2.trans (by linarith : t + δ ≤ 1)) hq0
          _ = δ := by simp
      linarith
    -- Finish by `le_of_forall_pos_lt_add`.
    have hle_diff : c_step * Real.log (k : ℝ) * (∫ s in t..p_b, hInf d (2 * k) s q) ≤
        hInf d k t q - hInf d k p_b q := by
      refine le_of_forall_pos_lt_add fun γ hγ => ?_
      let K_fac : ℝ := c_lvl * Real.log (k : ℝ) + 10
      have hK_pos : 0 < K_fac := by positivity
      let ε : ℝ := min (theta d p_a q / 4) (min (1 / 2) (γ / (4 * K_fac * (p_b - t + 4))))
      have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
      let δ : ℝ := min ((p_b - t) / 2) (γ / (4 * K_fac))
      have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
      have ha := happrox δ ε hδ_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith)) hε_pos
        (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      have hs := hsplit_δ δ hδ_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      have hI_le : (∫ s in t..p_b, hInf d (2 * k) s q) ≤ p_b - t := by
        have hanti : AntitoneOn (fun s => hInf d (2 * k) s q) (Set.Icc t p_b) :=
          fun s hs u hu hsu => hInf_anti_p d (2 * k) (ht0.le.trans hs.1) hsu (hu.2.trans hpb1.le) hq
        calc _ ≤ ∫ _s in t..p_b, (1 : ℝ) :=
              intervalIntegral.integral_mono_on (μ := volume) htb_lt.le
                (hanti.mono (by rw [Set.uIcc_of_le htb_lt.le])).intervalIntegrable intervalIntegrable_const
                fun s hs => hInf_le_one d (2 * k) (ht0.le.trans hs.1) (hs.2.trans hpb1.le) hq0
          _ = p_b - t := by simp
      have hε_1 : ε * (K_fac * (p_b - t + 4)) ≤ γ / 4 := by
        have h1 : ε ≤ γ / (4 * K_fac * (p_b - t + 4)) := (min_le_right _ _).trans (min_le_right _ _)
        have := (le_div_iff₀ (by positivity : 0 < 4 * K_fac * (p_b - t + 4))).mp h1
        linarith
      have hδ_1 : δ * K_fac ≤ γ / 4 := by
        have h1 : δ ≤ γ / (4 * K_fac) := min_le_right _ _
        have := (le_div_iff₀ (by positivity : 0 < 4 * K_fac)).mp h1
        linarith
      have hθ_le1 : theta d p_a q / 2 ≤ 1 := by linarith [theta_le_one d hpa0.le (lt_trans hpab hpb1).le hq]
      dsimp only [c_step] at *
      have hnn_clvl : 0 ≤ c_lvl * Real.log (k : ℝ) := by positivity
      have hK_ge : c_lvl * Real.log (k : ℝ) ≤ K_fac := by dsimp only [K_fac]; linarith
      have hε_half : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hε_θ : ε ≤ theta d p_a q / 4 := min_le_left _ _
      have hθe_nn : 0 ≤ theta d p_a q / 2 - ε := by linarith
      have hθe_le1 : theta d p_a q / 2 - ε ≤ 1 := by linarith
      have hI_nn : 0 ≤ ∫ s in t..p_b, hInf d (2 * k) s q :=
        intervalIntegral.integral_nonneg htb_lt.le fun s hs =>
          hInf_nonneg d (2 * k) (ht0.le.trans hs.1) (hs.2.trans hpb1.le) hq0
      have hδ_term : c_lvl * Real.log (k : ℝ) * (theta d p_a q / 2 - ε) * δ ≤ δ * K_fac := by
        calc _ ≤ K_fac * 1 * δ := mul_le_mul_of_nonneg_right
              (mul_le_mul hK_ge hθe_le1 hθe_nn hK_pos.le) hδ_pos.le
          _ = δ * K_fac := by ring
      have h1_term : c_lvl * Real.log (k : ℝ) * ε * (∫ s in t..p_b, hInf d (2 * k) s q) ≤
          K_fac * ε * (p_b - t) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hK_ge hε_pos.le) hI_le hI_nn (by positivity)
      have h2_term : c_lvl * Real.log (k : ℝ) * (theta d p_a q / 2 - ε) * ε ≤ K_fac * ε := by
        calc _ ≤ K_fac * 1 * ε := mul_le_mul_of_nonneg_right
              (mul_le_mul hK_ge hθe_le1 hθe_nn hK_pos.le) hε_pos.le
          _ = K_fac * ε := by ring
      have h3_term : c_lvl * Real.log (k : ℝ) * ε ≤ K_fac * ε :=
        mul_le_mul_of_nonneg_right hK_ge hε_pos.le
      have h4_term : 2 * ε ≤ K_fac * ε :=
        mul_le_mul_of_nonneg_right (by dsimp only [K_fac]; linarith) hε_pos.le
      have hs_mul := mul_le_mul_of_nonneg_left (sub_le_sub_right hs ε) (mul_nonneg hnn_clvl hθe_nn)
      have hdiff_eq : c_lvl * Real.log (k : ℝ) * (theta d p_a q / 2) * (∫ s in t..p_b, hInf d (2 * k) s q) -
          (c_lvl * Real.log (k : ℝ) * (theta d p_a q / 2 - ε) * ((∫ s in t..p_b, hInf d (2 * k) s q) - δ - ε) -
            c_lvl * Real.log (k : ℝ) * ε - 2 * ε) =
          c_lvl * Real.log (k : ℝ) * (theta d p_a q / 2 - ε) * δ +
          c_lvl * Real.log (k : ℝ) * ε * (∫ s in t..p_b, hInf d (2 * k) s q) +
          c_lvl * Real.log (k : ℝ) * (theta d p_a q / 2 - ε) * ε +
          c_lvl * Real.log (k : ℝ) * ε + 2 * ε := by ring
      linarith [ha, hs_mul, hdiff_eq, hδ_term, h1_term, h2_term, h3_term, h4_term, hε_1, hδ_1]
    linarith [hInf_nonneg d k hpb0.le hpb1.le hq0]
  -- Apply `simplex_iter_inf` to `h k t := hInf d (k₀ * k) t q`.
  let A_const : ℝ := c_step * (p_b - p_a)
  have hA_pos : 0 < A_const := by positivity
  let α : ℝ := min (1 / 2) (A_const * Real.log 2 / 8)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  let c_exp : ℝ := α
  let k_big : ℕ := max (4 * (k₀ + 1) ^ 2 + 16) (Nat.ceil (Real.exp (2 / α)))
  let C_h : ℝ := max (2 : ℝ) ((k_big : ℝ) ^ c_exp)
  refine ⟨C_h, c_exp, by positivity, hα_pos, fun k N_ext hk hkN => ?_⟩
  refine (hBox_le_hInf hkN hpb0.le hpb1.le hq0).trans ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_cases hsmall : k < k_big
  · have h1 := hInf_le_one d k hpb0.le hpb1.le hq0
    have h2 : (1 : ℝ) ≤ C_h * (k : ℝ) ^ (-c_exp) := by
      have hk_pow : (k : ℝ) ^ c_exp ≤ (k_big : ℝ) ^ c_exp :=
        Real.rpow_le_rpow hk_pos.le (by exact_mod_cast hsmall.le) hα_pos.le
      rw [Real.rpow_neg hk_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hk_pos _)]
      exact (one_mul _).trans_le (hk_pow.trans (le_max_right _ _))
    linarith
  · push Not at hsmall
    -- `j := ⌊α * log k / log 2⌋₊`.
    let j : ℕ := ⌊α * Real.log (k : ℝ) / Real.log 2⌋₊
    have hlogk_ge : 2 / α ≤ Real.log (k : ℝ) := by
      have h1 : Real.exp (2 / α) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hsmall))
      calc 2 / α = Real.log (Real.exp (2 / α)) := (Real.log_exp _).symm
        _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.exp_pos _) h1
    have h2j_le_sqrt : (2 : ℝ) ^ j ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
      have hj_le : (j : ℝ) ≤ (1 / 2 : ℝ) * Real.log (k : ℝ) / Real.log 2 :=
        (Nat.floor_le (by positivity)).trans (by
          have : α ≤ 1 / 2 := min_le_left _ _; gcongr)
      calc (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
        _ ≤ Real.exp ((1 / 2 : ℝ) * Real.log (k : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have := (le_div_iff₀ hlog2_pos).mp hj_le; linarith
        _ = (k : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_def_of_pos hk_pos, mul_comm]
    let k_s : ℕ := k / 2 ^ j
    have hks_ge_sqrt : (k : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (k_s : ℝ) := by
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hks_mul : k < (k_s + 1) * 2 ^ j := by
        have h1 := Nat.div_add_mod k (2 ^ j)
        have h2 := Nat.mod_lt k (Nat.pow_pos (a := 2) (n := j) (by norm_num))
        dsimp only [k_s]
        have h3 : (k / 2 ^ j + 1) * 2 ^ j = 2 ^ j * (k / 2 ^ j) + 2 ^ j := by ring
        omega
      have h1 : (k : ℝ) ≤ ((k_s : ℝ) + 1) * (2 : ℝ) ^ j := by exact_mod_cast hks_mul.le
      have h2 : (k : ℝ) ^ (1 / 2 : ℝ) ≤ (k_s : ℝ) + 1 := by
        have hsq : (k : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        nlinarith [Real.rpow_pos_of_pos hk_pos (1 / 2 : ℝ)]
      have hsqrt_ge4 : 4 ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
        have h16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 16 ≤ k by have := (le_max_left _ _).trans hsmall; omega)
        calc (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (k : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
      linarith
    have hks_ge_k0 : k₀ ≤ k_s := by
      have hsqrt_ge : (2 * (k₀ : ℝ) + 2) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (2 * (k₀ : ℝ) + 2) ^ (2 : ℕ) ≤ (k : ℝ) := by
          have hk_nat : 4 * (k₀ + 1) ^ 2 ≤ k := by
            have := (le_max_left _ _).trans hsmall; omega
          have : ((4 * (k₀ + 1) ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_nat
          push_cast at this; linarith
        calc 2 * (k₀ : ℝ) + 2 = ((2 * (k₀ : ℝ) + 2) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (k : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have : (k₀ : ℝ) ≤ (k_s : ℝ) := by linarith [hks_ge_sqrt]
      exact_mod_cast this
    -- Apply `simplex_iter_inf` with `c := c_step * Real.log (k_s : ℝ)`.
    have hsim := simplex_iter_inf (h := fun r t => hInf d (k_s * r) t q) hpab.le
      (mul_nonneg hcstep_pos.le (Real.log_nonneg (show (1 : ℝ) ≤ (k_s : ℝ) by exact_mod_cast (show 1 ≤ k_s by omega))))
      (fun r s hs u hu hsu => hInf_anti_p d (k_s * r) (hpa0.le.trans hs.1) hsu (hu.2.trans hpb1.le) hq)
      (fun r t hr ht => by
        have hlog_mono : Real.log (k_s : ℝ) ≤ Real.log ((k_s * r : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < k_s by omega)) (by exact_mod_cast (Nat.le_mul_of_pos_right k_s hr))
        have hs := hstep_inf (k_s * r) t (hks_ge_k0.trans (Nat.le_mul_of_pos_right k_s hr)) ht
        rw [show k_s * (2 * r) = 2 * (k_s * r) by ring]
        refine le_trans ?_ hs
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_mono hcstep_pos.le)
          (intervalIntegral.integral_nonneg ht.2 fun u hu =>
            hInf_nonneg d (2 * (k_s * r)) (hpa0.le.trans (ht.1.trans hu.1)) (hu.2.trans hpb1.le) hq0))
      j 1 le_rfl p_a ⟨le_rfl, hpab.le⟩
    have h1_ge := hsim.trans (hInf_le_one d (k_s * 1) hpa0.le (hpab.le.trans hpb1.le) hq0)
    have hrad_le : k_s * (2 ^ j * 1) ≤ k := by
      simp only [mul_one]; exact Nat.div_mul_le_self k (2 ^ j)
    have hinf_le_step : hInf d k p_b q ≤ hInf d (k_s * (2 ^ j * 1)) p_b q :=
      hInf_anti_k hrad_le hpb0 hpb1 hq
    -- Show `2 * j ≤ A_const * Real.log (k_s : ℝ)` so `(j! / (A_const * log k_s)^j) ≤ 2^(-j)`.
    have hj_half : 2 * (j : ℝ) ≤ A_const * Real.log (k_s : ℝ) := by
      have hks_pos : (0 : ℝ) < (k_s : ℝ) := by exact_mod_cast (show 0 < k_s by omega)
      have hlog_ks : Real.log (k : ℝ) / 4 ≤ Real.log (k_s : ℝ) := by
        -- `k_s ≥ k^(1/2) / 2 ≥ k^(1/4)` since `k ≥ 16`.
        have h16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 16 ≤ k by have := (le_max_left _ _).trans hsmall; omega)
        have hq4 : (k : ℝ) ^ (1 / 4 : ℝ) ≤ (k_s : ℝ) := by
          have h2 : (2 : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
            calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
                  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ (k : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
          have hmul : (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hk_pos]; norm_num
          have hhalf : (k : ℝ) ^ (1 / 4 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) / 2 := by nlinarith
          exact hhalf.trans hks_ge_sqrt
        calc Real.log (k : ℝ) / 4 = Real.log ((k : ℝ) ^ (1 / 4 : ℝ)) := by rw [Real.log_rpow hk_pos]; ring
          _ ≤ Real.log (k_s : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hk_pos _) hq4
      have hj_le : (j : ℝ) ≤ (A_const * Real.log 2 / 8) * Real.log (k : ℝ) / Real.log 2 :=
        (Nat.floor_le (by positivity)).trans (by have : α ≤ A_const * Real.log 2 / 8 := min_le_right _ _; gcongr)
      have hj_le' : (j : ℝ) ≤ A_const * Real.log (k : ℝ) / 8 := by
        refine hj_le.trans_eq ?_; field_simp
      nlinarith
    have hfac_bd : ((A_const * Real.log (k_s : ℝ)) ^ j / (j.factorial : ℝ))⁻¹ ≤ (2 : ℝ) ^ (-(j : ℤ)) := by
      have hfac := factorial_le_pow_self j
      have hAj_pos : 0 < A_const * Real.log (k_s : ℝ) := by
        have : 0 < Real.log (k_s : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k_s by omega))
        positivity
      rw [inv_div, zpow_neg, zpow_natCast, ← inv_pow]
      calc (j.factorial : ℝ) / (A_const * Real.log (k_s : ℝ)) ^ j
          ≤ ((j : ℝ) ^ j) / (A_const * Real.log (k_s : ℝ)) ^ j := by
            gcongr; exact_mod_cast hfac
        _ = ((j : ℝ) / (A_const * Real.log (k_s : ℝ))) ^ j := (div_pow _ _ _).symm
        _ ≤ (2 : ℝ)⁻¹ ^ j := pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hAj_pos]; linarith) j
    have hpow_k : (2 : ℝ) ^ (-(j : ℤ)) ≤ 2 * (k : ℝ) ^ (-c_exp) := by
      have hj_gt : α * Real.log (k : ℝ) / Real.log 2 - 1 ≤ (j : ℝ) :=
        (Nat.sub_one_lt_floor _).le
      calc (2 : ℝ) ^ (-(j : ℤ)) = Real.exp (-(j : ℝ) * Real.log 2) := by
            rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Int.cast_neg, Int.cast_natCast, mul_comm]
        _ ≤ Real.exp (Real.log 2 - α * Real.log (k : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have := (div_le_iff₀ hlog2_pos).mp (by linarith : α * Real.log (k : ℝ) / Real.log 2 ≤ (j : ℝ) + 1)
            linarith
        _ = 2 * (k : ℝ) ^ (-c_exp) := by
            rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2),
                div_eq_mul_inv, ← Real.exp_neg, Real.rpow_def_of_pos hk_pos]; dsimp only [c_exp]; ring_nf
    calc hInf d k p_b q ≤ hInf d (k_s * (2 ^ j * 1)) p_b q := hinf_le_step
      _ ≤ ((A_const * Real.log (k_s : ℝ)) ^ j / (j.factorial : ℝ))⁻¹ := by
          have hpos : 0 < (A_const * Real.log (k_s : ℝ)) ^ j / (j.factorial : ℝ) := by
            have : 0 < Real.log (k_s : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k_s by omega))
            positivity
          rw [show (c_step * Real.log (k_s : ℝ) * (p_b - p_a)) = A_const * Real.log (k_s : ℝ) by dsimp only [A_const]; ring] at h1_ge
          rw [inv_eq_one_div, le_div_iff₀ hpos]; linarith
      _ ≤ (2 : ℝ) ^ (-(j : ℤ)) := hfac_bd
      _ ≤ 2 * (k : ℝ) ^ (-c_exp) := hpow_k
      _ ≤ C_h * (k : ℝ) ^ (-c_exp) := by gcongr; exact le_max_left _ _

end FkSlab
