import FkSlab.LinksLattice

/-!
# §3 Deficits → Axial Step (`\eqref{step}`) and §4 Scale-Ratio Dichotomy

This module completes the *Deficits* step of Lemma `links` (§3) and the scale-ratio lemma of §4:
1. `deficit_pair_sum_lower`: for `s < rScale d a u p₀ q T` (`u = θ(p_-)/4`),
   `∑ x ∈ B_s, ∑ y ∈ B_s, φ^0_{B_T, p₀, q}(x ↔ y) ≥ c * |B_s|^2 / ((log T)^2 + 1)`.
2. `deficit_axial_step` (`\eqref{step}`): extracts `L_s ∈ [2s / (log T)^3, 4s]` such that in
   free `B_{6T}` at `p₀`, `0` connects to `±L_s e_j` with probability `≥ c / (log T)^4` for every
   axis `j : Fin d` and both signs.
3. `exists_good_r_ratio` (§4): for any `0 < ε < 1/4` and any `N₀`, there exists `N ≥ N₀` such
   that with `T = ⌊N^(1-ε)⌋`, `r(N) ≤ N^(2ε) r(T)`.
-/

namespace FkSlab

open FinGraph

/-! ### 1. Deficits pair-sum lower bound -/

/-- Translation invariance helper: for any `x ∈ Box d s` (`s ≤ T ≤ N`), the probability under
`φ^1_{B_N, t, q}` that `x` connects to `∂B_T` inside `B_T` is at least `theta d t q`. -/
lemma wired_arm_in_subbox_ge_theta {d s T N : ℕ} (hsT : s ≤ T) (hTN : T ≤ N)
    {t q : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hq : 1 ≤ q)
    (x : {w : Site d // w ∈ Box d s}) :
    theta d t q ≤ (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) t q
      (fun ω => hasArmInBox (resBoxCfg hTN ω) ⟨x.1, Box_subset_Box_lat hsT x.2⟩) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- `theta d t q ≤ wiredArmProb d N t q`, and wait: we need an arm starting at `x` to `∂B_T`,
  -- which is implied by an arm starting at `x` to `∂(x + B_{N + s})`!
  -- By `wiredArmProb_eq_translate` and domain Markov, `φ^1_{B_N}(x ↔ ∂B_N) ≥ θ(t)`!
  -- Since `x ∈ B_s ⊆ B_T ⊆ B_N`, any path from `x` to `∂B_N` hits `∂B_T` inside `B_T`!
  let xN : {w : Site d // w ∈ Box d N} := ⟨x.1, Box_subset_Box_lat (hsT.trans hTN) x.2⟩
  let xT : {w : Site d // w ∈ Box d T} := ⟨x.1, Box_subset_Box_lat hsT x.2⟩
  let R_big := N + s
  have hBN_in_big : Box d N ⊆ translateRegion x.1 (Box d R_big) := fun w hw => by
    rw [mem_translateRegion_iff]; refine mem_Box_iff.mpr fun j => ?_
    have h1 := mem_Box_iff.mp hw j; have h2 := mem_Box_iff.mp x.2 j
    simp only [Pi.sub_apply]; omega
  -- Compare `φ^1_{B_N}(x ↔ ∂B_N) ≥ φ^1_{x + B_{N+s}}(x ↔ ∂(x + B_{N+s})) = wiredArmProb d (N+s) t q ≥ θ(t)`.
  have h1 : theta d t q ≤ wiredArmProb d R_big t q :=
    theta_le_wiredArmProb d R_big ht0.le ht1.le hq
  have h2 : wiredArmProb d R_big t q =
      (regionGraph (translateRegion x.1 (Box d R_big))).fkEventProb
        (wiredPartition (translateRegion x.1 (Box d R_big))) t q
        (fun ω => ∃ y : {w : Site d // w ∈ translateRegion x.1 (Box d R_big)},
          y.1 ∈ innerBoundary (translateRegion x.1 (Box d R_big)) ∧
          (regionGraph (translateRegion x.1 (Box d R_big))).connRel freePartition ω
            ⟨x.1, by rw [mem_translateRegion_iff]; simpa using zero_mem_Box d R_big⟩ y) :=
    wiredArmProb_eq_translate x.1 R_big t q
  have h3 : (regionGraph (translateRegion x.1 (Box d R_big))).fkEventProb
        (wiredPartition (translateRegion x.1 (Box d R_big))) t q
        (fun ω => ∃ y : {w : Site d // w ∈ translateRegion x.1 (Box d R_big)},
          y.1 ∈ innerBoundary (translateRegion x.1 (Box d R_big)) ∧
          (regionGraph (translateRegion x.1 (Box d R_big))).connRel freePartition ω
            ⟨x.1, by rw [mem_translateRegion_iff]; simpa using zero_mem_Box d R_big⟩ y) ≤
      (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) t q
        (fun ω => ∃ y : {w : Site d // w ∈ Box d N},
          y.1 ∈ innerBoundary (Box d N) ∧
          (regionGraph (Box d N)).connRel freePartition ω xN y) := by
    have hle := region_le_wired hBN_in_big (wiredPartition (translateRegion x.1 (Box d R_big)))
      (fun u v hr => by
        rcases hr with rfl | ⟨hu, hv⟩
        · exact Or.inl rfl
        · have hnot : ∀ w : Site d, w ∈ innerBoundary (translateRegion x.1 (Box d R_big)) →
              w ∉ Box d N ∨ w ∈ innerBoundary (Box d N) := fun w hw => by
            by_cases hm : w ∈ Box d N
            · right; rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff] at hw
              rw [mem_innerBoundary_Box_iff]; refine ⟨hm, ?_⟩
              obtain ⟨_, j, hj | hj⟩ := hw <;>
                (have h1' := mem_Box_iff.mp hm j; have h2' := mem_Box_iff.mp x.2 j
                 simp only [Pi.sub_apply] at hj; refine ⟨j, ?_⟩; first | (left; omega) | (right; omega))
            · exact Or.inl hm
          rcases hnot u.1 hu with h1 | h1 <;> rcases hnot v.1 hv with h2 | h2
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      ht0 ht1 hq
      (A := fun ω => ∃ y : {w : Site d // w ∈ Box d N},
        y.1 ∈ innerBoundary (Box d N) ∧ (regionGraph (Box d N)).connRel freePartition ω xN y)
      (fun ω₁ ω₂ hle ⟨y, hyb, hcr⟩ => ⟨y, hyb, connRel_mono_cfg _ _ hle hcr⟩)
    refine le_trans ?_ hle
    unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : ∃ y : {w : Site d // w ∈ translateRegion x.1 (Box d R_big)},
        y.1 ∈ innerBoundary (translateRegion x.1 (Box d R_big)) ∧
        (regionGraph (translateRegion x.1 (Box d R_big))).connRel freePartition ω
          ⟨x.1, by rw [mem_translateRegion_iff]; simpa using zero_mem_Box d R_big⟩ y
    · have hbd : ∀ w : Site d, w ∈ Box d N → w ∈ innerBoundary (translateRegion x.1 (Box d R_big)) →
          w ∈ innerBoundary (Box d N) := fun w hw hwb => by
        rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff] at hwb
        rw [mem_innerBoundary_Box_iff]; refine ⟨hw, ?_⟩
        obtain ⟨_, j, hj | hj⟩ := hwb <;>
          (have h1' := mem_Box_iff.mp hw j; have h2' := mem_Box_iff.mp x.2 j
           simp only [Pi.sub_apply] at hj; refine ⟨j, ?_⟩; first | (left; omega) | (right; omega))
      have hr := arm_restrict_to_subbox hBN_in_big (Box_subset_Box_lat (hsT.trans hTN) x.2) hbd ω h
      rw [ite_eq_left h, ite_eq_left hr]
    · rw [ite_eq_right h]; split_ifs
      · exact (regionGraph (translateRegion x.1 (Box d R_big))).fkProb_nonneg _ ht0.le ht1.le hq0 ω
      · rfl
  have h4 : (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) t q
        (fun ω => ∃ y : {w : Site d // w ∈ Box d N},
          y.1 ∈ innerBoundary (Box d N) ∧
          (regionGraph (Box d N)).connRel freePartition ω xN y) ≤
      (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) t q
        (fun ω => hasArmInBox (resBoxCfg hTN ω) xT) := by
    unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : ∃ y : {w : Site d // w ∈ Box d N},
        y.1 ∈ innerBoundary (Box d N) ∧ (regionGraph (Box d N)).connRel freePartition ω xN y
    · have hbd : ∀ w : Site d, w ∈ Box d T → w ∈ innerBoundary (Box d N) → w ∈ innerBoundary (Box d T) :=
        fun w hw hwb => by
          rw [mem_innerBoundary_Box_iff] at hwb ⊢; obtain ⟨_, j, hj | hj⟩ := hwb
          · exact ⟨hw, j, Or.inl (by have := mem_Box_iff.mp hw j; omega)⟩
          · exact ⟨hw, j, Or.inr (by have := mem_Box_iff.mp hw j; omega)⟩
      have hr := arm_restrict_to_subbox (Box_subset_Box_lat hTN) (Box_subset_Box_lat hsT x.2) hbd ω h
      have hr' : hasArmInBox (resBoxCfg hTN ω) xT := hr
      rw [ite_eq_left h, ite_eq_left hr']
    · rw [ite_eq_right h]; split_ifs
      · exact (regionGraph (Box d N)).fkProb_nonneg _ ht0.le ht1.le hq0 ω
      · rfl
  linarith

set_option maxHeartbeats 800000 in
/-- **§3 Deficits pair-sum lower bound**:
if `s ≤ T`, `p_- < p₀`, `u = theta d p_- q / 4 > 0`, `T ≥ 3`, and
`exp(-(log T)^2) < infDeficitProb d s T u p₀ q`, then
`∑ x ∈ B_s, ∑ y ∈ B_s, φ^0_{B_T, p₀, q}(x ↔ y) ≥ (18 * (p₀ - p_-) * u^2) * |B_s|^2 / ((log T)^2 + log 2)`. -/
theorem deficit_pair_sum_lower {d s T : ℕ} (hsT : s ≤ T)
    {p_m p₀ q : ℝ} (hpm0 : 0 < p_m) (hpm0_lt : p_m < p₀) (hp01 : p₀ < 1) (hq : 1 ≤ q)
    (hdef : Real.exp (-(Real.log (T : ℝ)) ^ 2) < infDeficitProb d s T (theta d p_m q / 4) p₀ q) :
    let u := theta d p_m q / 4
    18 * (p₀ - p_m) * u ^ 2 * ((Box d s).card : ℝ) ^ 2 / ((Real.log (T : ℝ)) ^ 2 + Real.log 2) ≤
    ∑ x ∈ (Box d s).attach, ∑ y ∈ (Box d s).attach,
      (regionGraph (Box d T)).fkEventProb freePartition p₀ q
        (fun ω => (regionGraph (Box d T)).connRel freePartition ω
          ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ⟨y.1, Box_subset_Box_lat hsT y.2⟩) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let u : ℝ := theta d p_m q / 4
  have hu_nn : 0 ≤ u := div_nonneg (theta_nonneg d hpm0.le (hpm0_lt.trans hp01).le hq) (by norm_num)
  have hε_pos : 0 < Real.exp (-(Real.log (T : ℝ)) ^ 2) := Real.exp_pos _
  obtain ⟨N, hTN, hPN⟩ := exists_N_deficit_ge_half hsT hε_pos hdef
  let GN := regionGraph (Box d N)
  let GT := regionGraph (Box d T)
  let B := deficitEvent (d := d) hsT hTN u
  have hB_pos : 0 < GN.fkEventProb (wiredPartition (Box d N)) p₀ q B := lt_trans (by positivity) hPN
  obtain ⟨t, π, ht, hBt, hπ_nn, hπ_sum, hπ_supp, hπ_m1, hπ_m2, hchg_le⟩ :=
    exists_param_cond_dec_coupling GN (wiredPartition (Box d N)) hpm0 hpm0_lt hp01 hq B
      (deficitEvent_dec hsT hTN u) hB_pos
  have ht0 : 0 < t := lt_of_lt_of_le hpm0 ht.1
  have ht1 : t < 1 := lt_of_le_of_lt ht.2 hp01
  -- Log bound: `log (1 / P_N(B)) ≤ (log T)^2 + log 2`.
  have hlog_bd : Real.log (1 / GN.fkEventProb (wiredPartition (Box d N)) p₀ q B) ≤
      (Real.log (T : ℝ)) ^ 2 + Real.log 2 := by
    have hinv : 1 / GN.fkEventProb (wiredPartition (Box d N)) p₀ q B ≤
        2 * Real.exp ((Real.log (T : ℝ)) ^ 2) := by
      rw [div_le_iff₀ hB_pos]
      have h1 : Real.exp (-(Real.log (T : ℝ)) ^ 2) / 2 < GN.fkEventProb (wiredPartition (Box d N)) p₀ q B := hPN
      have h2 : Real.exp ((Real.log (T : ℝ)) ^ 2) * Real.exp (-(Real.log (T : ℝ)) ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos ((Real.log (T : ℝ)) ^ 2)]
    calc Real.log (1 / GN.fkEventProb (wiredPartition (Box d N)) p₀ q B)
        ≤ Real.log (2 * Real.exp ((Real.log (T : ℝ)) ^ 2)) :=
          Real.log_le_log (by positivity) hinv
      _ = (Real.log (T : ℝ)) ^ 2 + Real.log 2 := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring
  -- Define `M`, `K`, `Q` on pairs `(ω₁, ω₂)` (restricted to `Box d T`).
  let M (pr : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)} ×
              Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)}) : ℝ :=
    (((Box d s).attach.filter fun x =>
      hasArmInBox (resBoxCfg hTN pr.2) ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ∧
      ¬ hasArmInBox (resBoxCfg hTN pr.1) ⟨x.1, Box_subset_Box_lat hsT x.2⟩).card : ℝ)
  let K (pr : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)} ×
              Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)}) : ℝ :=
    2 * ((openCount pr.2 : ℝ) - (openCount pr.1 : ℝ))
  let Q (pr : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)} ×
              Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)}) : ℝ :=
    (((Box d s).attach ×ˢ (Box d s).attach).filter fun xy =>
      ¬ hasArmInBox (resBoxCfg hTN pr.1) ⟨xy.1.1, Box_subset_Box_lat hsT xy.1.2⟩ ∧
      GT.connRel freePartition (resBoxCfg hTN pr.1)
        ⟨xy.1.1, Box_subset_Box_lat hsT xy.1.2⟩ ⟨xy.2.1, Box_subset_Box_lat hsT xy.2.2⟩).card
  -- Pointwise: `M(pr)^2 ≤ K(pr) * Q(pr)` on support of `π` (since `chg_T ≤ chg_N`).
  have hMKQ : ∀ pr, 0 < π pr → M pr ^ 2 ≤ K pr * Q pr := by
    intro pr hpos
    have hle : pr.1 ≤ pr.2 := hπ_supp pr.1 pr.2 hpos
    have hleT : resBoxCfg hTN pr.1 ≤ resBoxCfg hTN pr.2 := fun e he => hle _ he
    have hdet := lost_arm_cs_det hsT hleT
    have hdiff_le : ((openCount (resBoxCfg hTN pr.2) : ℝ) - (openCount (resBoxCfg hTN pr.1) : ℝ)) ≤
        ((openCount pr.2 : ℝ) - (openCount pr.1 : ℝ)) := by
      let emb (e : {e : LatticeEdge d // e ∈ inducedEdges (Box d T)}) :
          {e : LatticeEdge d // e ∈ inducedEdges (Box d N)} :=
        ⟨e.1, by
          rcases Finset.mem_filter.mp e.2 with ⟨hp, hd⟩
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat hTN h1, h2⟩,
            Box_subset_Box_lat hTN hd⟩⟩
      let chgT := Finset.univ.filter fun e : {e : LatticeEdge d // e ∈ inducedEdges (Box d T)} =>
        resBoxCfg hTN pr.1 e = false ∧ resBoxCfg hTN pr.2 e = true
      let chgN := Finset.univ.filter fun e : {e : LatticeEdge d // e ∈ inducedEdges (Box d N)} =>
        pr.1 e = false ∧ pr.2 e = true
      have hcard_eq : ∀ {E' : Type} [Fintype E'] [DecidableEq E'] (ω₁ ω₂ : Config E'), ω₁ ≤ ω₂ →
          ((Finset.univ.filter fun e : E' => ω₁ e = false ∧ ω₂ e = true).card : ℝ) =
          (openCount ω₂ : ℝ) - (openCount ω₁ : ℝ) := by
        intro E' _ _ ω₁ ω₂ hω
        let o1 := Finset.univ.filter fun e : E' => ω₁ e = true
        let o2 := Finset.univ.filter fun e : E' => ω₂ e = true
        have hsub : o1 ⊆ o2 := fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω e (Finset.mem_filter.mp he).2⟩
        have hsd : (Finset.univ.filter fun e : E' => ω₁ e = false ∧ ω₂ e = true) = o2 \ o1 := by
          ext e; simp only [o1, o2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          cases ω₁ e <;> cases ω₂ e <;> decide
        have hc : (Finset.univ.filter fun e : E' => ω₁ e = false ∧ ω₂ e = true).card + o1.card = o2.card := by
          rw [hsd]; exact Finset.card_sdiff_add_card_eq_card hsub
        have hcast : ((Finset.univ.filter fun e : E' => ω₁ e = false ∧ ω₂ e = true).card : ℝ) +
            (o1.card : ℝ) = (o2.card : ℝ) := by exact_mod_cast hc
        unfold openCount; linarith
      rw [← hcard_eq _ _ hleT, ← hcard_eq _ _ hle]
      have hsub_img : chgT.image emb ⊆ chgN := fun e' he' => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      have hinj : Function.Injective emb := fun _ _ h => Subtype.ext (congrArg (fun z : {e : LatticeEdge d // e ∈ inducedEdges (Box d N)} => z.1) h)
      have hnat : chgT.card ≤ chgN.card :=
        (Finset.card_image_of_injective chgT hinj).symm.le.trans (Finset.card_le_card hsub_img)
      exact_mod_cast hnat
    refine hdet.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  -- Apply `deficit_cs_expect` on the support of `π` using `M' pr := if 0 < π pr then M pr else 0`.
  let M' (pr : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)} ×
               Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)}) : ℝ :=
    if 0 < π pr then M pr else 0
  have hM'_eq : ∑ pr, π pr * M' pr = ∑ pr, π pr * M pr :=
    Finset.sum_congr rfl fun pr _ => by
      by_cases hpos : 0 < π pr
      · dsimp only [M']; rw [ite_eq_left hpos]
      · have hz : π pr = 0 := le_antisymm (le_of_not_gt hpos) (hπ_nn pr); rw [hz, zero_mul, zero_mul]
  have hcs := deficit_cs_expect π hπ_nn M' (fun pr => max (K pr) 0) Q
    (fun _ => le_max_right _ _) (fun _ => Nat.cast_nonneg _)
    (fun pr => by
      by_cases hpos : 0 < π pr
      · dsimp only [M']; rw [ite_eq_left hpos]
        have hle : pr.1 ≤ pr.2 := hπ_supp pr.1 pr.2 hpos
        have hKnn : 0 ≤ K pr := by
          have : (openCount pr.1 : ℝ) ≤ (openCount pr.2 : ℝ) := by exact_mod_cast openCount_le_of_le hle
          dsimp only [K]; linarith
        rw [max_eq_left hKnn]; exact hMKQ pr hpos
      · dsimp only [M']; rw [ite_eq_right hpos, zero_pow (by norm_num)]
        exact mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _))
  rw [hM'_eq] at hcs
  -- Lower bound `E_π[M] ≥ 3 * u * |B_s|`.
  have hM_ge : 3 * u * ((Box d s).card : ℝ) ≤ ∑ pr, π pr * M pr := by
    have hpt : ∀ pr, 0 < π pr →
        (armCountInBox hsT (resBoxCfg hTN pr.2) : ℝ) - (armCountInBox hsT (resBoxCfg hTN pr.1) : ℝ) ≤ M pr := by
      intro pr _
      let s1 := (Box d s).attach.filter fun x => hasArmInBox (resBoxCfg hTN pr.1) ⟨x.1, Box_subset_Box_lat hsT x.2⟩
      let s2 := (Box d s).attach.filter fun x => hasArmInBox (resBoxCfg hTN pr.2) ⟨x.1, Box_subset_Box_lat hsT x.2⟩
      have hsd : s2 \ s1 = (Box d s).attach.filter fun x =>
          hasArmInBox (resBoxCfg hTN pr.2) ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ∧
          ¬ hasArmInBox (resBoxCfg hTN pr.1) ⟨x.1, Box_subset_Box_lat hsT x.2⟩ := by
        ext x; simp only [s1, s2, Finset.mem_sdiff, Finset.mem_filter]; tauto
      have hcard : s2.card ≤ (s2 \ s1).card + s1.card := Finset.card_le_card_sdiff_add_card
      have hcast : (s2.card : ℝ) ≤ ((s2 \ s1).card : ℝ) + (s1.card : ℝ) := by exact_mod_cast hcard
      dsimp only [M, armCountInBox]; rw [← hsd]; linarith
    have hE2 : 4 * u * ((Box d s).card : ℝ) ≤ ∑ pr, π pr * (armCountInBox hsT (resBoxCfg hTN pr.2) : ℝ) := by
      rw [Fintype.sum_prod_type_right]
      have heq2 : (∑ ω₂, (∑ ω₁, π (ω₁, ω₂)) * (armCountInBox hsT (resBoxCfg hTN ω₂) : ℝ)) =
          ∑ x ∈ (Box d s).attach, GN.fkEventProb (wiredPartition (Box d N)) t q
            (fun ω => hasArmInBox (resBoxCfg hTN ω) ⟨x.1, Box_subset_Box_lat hsT x.2⟩) := by
        simp_rw [hπ_m2]; unfold armCountInBox fkEventProb
        have hcnt : ∀ ω, ((Finset.filter (fun x : {w : Site d // w ∈ Box d s} =>
            hasArmInBox (resBoxCfg hTN ω) ⟨x.1, Box_subset_Box_lat hsT x.2⟩) (Box d s).attach).card : ℝ) =
            ∑ x ∈ (Box d s).attach, if hasArmInBox (resBoxCfg hTN ω) ⟨x.1, Box_subset_Box_lat hsT x.2⟩ then (1 : ℝ) else 0 :=
          fun _ => by rw [Finset.sum_boole]
        simp_rw [hcnt, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ω _ => by
          by_cases h : hasArmInBox (resBoxCfg hTN ω) ⟨x.1, Box_subset_Box_lat hsT x.2⟩ <;> simp [h]
      simp_rw [Finset.sum_mul] at heq2 ⊢; rw [heq2]
      calc 4 * u * ((Box d s).card : ℝ)
          = ∑ _x ∈ (Box d s).attach, theta d p_m q := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; dsimp only [u]; ring
        _ ≤ ∑ _x ∈ (Box d s).attach, theta d t q :=
            Finset.sum_le_sum fun _ _ => theta_mono_p d hpm0.le ht.1 ht1.le hq
        _ ≤ _ := Finset.sum_le_sum fun x _ => wired_arm_in_subbox_ge_theta hsT hTN ht0 ht1 hq x
    have hE1 : ∑ pr, π pr * (armCountInBox hsT (resBoxCfg hTN pr.1) : ℝ) ≤ u * ((Box d s).card : ℝ) := by
      calc _ ≤ ∑ pr, π pr * (u * ((Box d s).card : ℝ)) := Finset.sum_le_sum fun pr _ => by
            by_cases hpos : 0 < π pr
            · have hB1 : B pr.1 := by
                by_contra hn; have h0 : ∑ ω₂, π (pr.1, ω₂) = 0 := by rw [hπ_m1, ite_eq_right hn]
                have := Finset.single_le_sum (fun ω₂ _ => hπ_nn (pr.1, ω₂)) (Finset.mem_univ pr.2)
                linarith
              exact mul_le_mul_of_nonneg_left (le_of_lt hB1) hpos.le
            · have hz : π pr = 0 := le_antisymm (le_of_not_gt hpos) (hπ_nn pr); rw [hz, zero_mul, zero_mul]
        _ = u * ((Box d s).card : ℝ) := by rw [← Finset.sum_mul, hπ_sum, one_mul]
    have hdiff_le : ∑ pr, π pr * ((armCountInBox hsT (resBoxCfg hTN pr.2) : ℝ) -
        (armCountInBox hsT (resBoxCfg hTN pr.1) : ℝ)) ≤ ∑ pr, π pr * M pr :=
      Finset.sum_le_sum fun pr _ => by
        by_cases hpos : 0 < π pr
        · exact mul_le_mul_of_nonneg_left (hpt pr hpos) hpos.le
        · have hz : π pr = 0 := le_antisymm (le_of_not_gt hpos) (hπ_nn pr); rw [hz, zero_mul, zero_mul]
    have hsub : (∑ pr, π pr * ((armCountInBox hsT (resBoxCfg hTN pr.2) : ℝ) -
        (armCountInBox hsT (resBoxCfg hTN pr.1) : ℝ))) =
        (∑ pr, π pr * (armCountInBox hsT (resBoxCfg hTN pr.2) : ℝ)) -
        (∑ pr, π pr * (armCountInBox hsT (resBoxCfg hTN pr.1) : ℝ)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  -- Upper bound `E_π[Q] ≤ ∑ x, ∑ y, φ^0_{B_T, p₀, q}(x ↔ y)` via `nonbdy_conn_le_free_box_cond`!
  have hQ_le : ∑ pr, π pr * Q pr ≤
      ∑ x ∈ (Box d s).attach, ∑ y ∈ (Box d s).attach,
        GT.fkEventProb freePartition p₀ q
          (fun ω => GT.connRel freePartition ω
            ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ⟨y.1, Box_subset_Box_lat hsT y.2⟩) := by
    let B_K (K_set : Finset {w : Site d // w ∈ Box d T}) : Prop :=
      (((Box d s).attach.filter fun x => ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ∈ K_set).card : ℝ) <
        u * ((Box d s).card : ℝ)
    have hB_iff : ∀ ω, B ω ↔ B_K (Finset.univ.filter fun v => hasArmInBox (resBoxCfg hTN ω) v) := by
      intro ω; dsimp only [B, deficitEvent, B_K, armCountInBox]
      suffices heq : ((Box d s).attach.filter fun x => hasArmInBox (resBoxCfg hTN ω) ⟨x.1, Box_subset_Box_lat hsT x.2⟩) =
          ((Box d s).attach.filter fun x => ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ∈
            Finset.univ.filter fun v => hasArmInBox (resBoxCfg hTN ω) v) by rw [heq]
      ext x; simp
    have hQ_eq : ∑ pr, π pr * Q pr =
        (∑ x ∈ (Box d s).attach, ∑ y ∈ (Box d s).attach,
          GN.fkEventProb (wiredPartition (Box d N)) t q
            (fun ω₁ => B_K (Finset.univ.filter fun v => hasArmInBox (resBoxCfg hTN ω₁) v) ∧
              ¬ hasArmInBox (resBoxCfg hTN ω₁) ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ∧
              GT.connRel freePartition (resBoxCfg hTN ω₁)
                ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ⟨y.1, Box_subset_Box_lat hsT y.2⟩)) /
        GN.fkEventProb (wiredPartition (Box d N)) t q B := by
      rw [Fintype.sum_prod_type]
      have hQ1 : (∑ ω₁, (∑ ω₂, π (ω₁, ω₂)) * Q (ω₁, ω₁)) =
          (∑ ω₁, if B ω₁ then GN.fkProb (wiredPartition (Box d N)) t q ω₁ * Q (ω₁, ω₁) else 0) /
          GN.fkEventProb (wiredPartition (Box d N)) t q B := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ω₁ _ => ?_
        rw [hπ_m1]; dsimp only [Q]; split_ifs <;> ring
      have hQ_ind : ∀ ω₁, (∑ ω₂, π (ω₁, ω₂) * Q (ω₁, ω₂)) = (∑ ω₂, π (ω₁, ω₂)) * Q (ω₁, ω₁) :=
        fun ω₁ => by rw [Finset.sum_mul]
      simp_rw [hQ_ind]; rw [hQ1]; congr 1
      have hcnt : ∀ ω₁, Q (ω₁, ω₁) = ∑ x ∈ (Box d s).attach, ∑ y ∈ (Box d s).attach,
          if ¬ hasArmInBox (resBoxCfg hTN ω₁) ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ∧
             GT.connRel freePartition (resBoxCfg hTN ω₁)
               ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ⟨y.1, Box_subset_Box_lat hsT y.2⟩ then (1 : ℝ) else 0 := by
        intro ω₁; dsimp only [Q]
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          by_cases h : ¬ hasArmInBox (resBoxCfg hTN ω₁) ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ∧
              GT.connRel freePartition (resBoxCfg hTN ω₁)
                ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ⟨y.1, Box_subset_Box_lat hsT y.2⟩
          · rw [ite_eq_left h, ite_eq_left h]; norm_num
          · rw [ite_eq_right h, ite_eq_right h]
      simp_rw [hcnt, Finset.mul_sum]
      calc _ = ∑ ω₁, ∑ x ∈ (Box d s).attach, ∑ y ∈ (Box d s).attach,
              if B_K (Finset.univ.filter fun v => hasArmInBox (resBoxCfg hTN ω₁) v) ∧
                ¬ hasArmInBox (resBoxCfg hTN ω₁) ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ∧
                GT.connRel freePartition (resBoxCfg hTN ω₁)
                  ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ⟨y.1, Box_subset_Box_lat hsT y.2⟩
              then GN.fkProb (wiredPartition (Box d N)) t q ω₁ else 0 :=
            Finset.sum_congr rfl fun ω₁ _ => by
              by_cases hB1 : B ω₁
              · rw [ite_eq_left hB1]
                exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
                  have hBK1 := (hB_iff ω₁).mp hB1
                  by_cases hc : ¬ hasArmInBox (resBoxCfg hTN ω₁) ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ∧
                      GT.connRel freePartition (resBoxCfg hTN ω₁)
                        ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ⟨y.1, Box_subset_Box_lat hsT y.2⟩
                  · rw [ite_eq_left hc, ite_eq_left ⟨hBK1, hc⟩, mul_one]
                  · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2), mul_zero]
              · rw [ite_eq_right hB1]
                exact (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
                  ite_eq_right (fun h => hB1 ((hB_iff ω₁).mpr h.1))).symm
        _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => by
                unfold fkEventProb; exact Finset.sum_congr rfl fun ω₁ _ => by
                  by_cases h : B_K (Finset.univ.filter fun v => hasArmInBox (resBoxCfg hTN ω₁) v) ∧
                    ¬ hasArmInBox (resBoxCfg hTN ω₁) ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ∧
                    GT.connRel freePartition (resBoxCfg hTN ω₁)
                      ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ⟨y.1, Box_subset_Box_lat hsT y.2⟩
                  · rw [ite_eq_left h, ite_eq_left h]
                  · rw [ite_eq_right h, ite_eq_right h]
    have hPB_eq : GN.fkEventProb (wiredPartition (Box d N)) t q
        (fun ω => B_K (Finset.univ.filter fun v => hasArmInBox (resBoxCfg hTN ω) v)) =
        GN.fkEventProb (wiredPartition (Box d N)) t q B := by
      unfold fkEventProb; exact Finset.sum_congr rfl fun ω _ => by
        by_cases h : B ω
        · rw [ite_eq_left h, ite_eq_left ((hB_iff ω).mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hB_iff ω).mpr h'))]
    rw [hQ_eq, div_le_iff₀ hBt, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun y _ => ?_
    have hcond := nonbdy_conn_le_free_box_cond hTN ht0 ht1 hq
      ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ⟨y.1, Box_subset_Box_lat hsT y.2⟩ B_K
    rw [hPB_eq] at hcond
    have hmono := GT.fkEventProb_mono_param (ξ₁ := freePartition) (ξ₂ := freePartition) le_rfl
      ht0.le ht.2 hp01.le hq
      (A := fun ω => GT.connRel freePartition ω ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ⟨y.1, Box_subset_Box_lat hsT y.2⟩)
      (fun _ _ hle hr => connRel_mono_cfg _ _ hle hr)
    exact hcond.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hmono hBt.le)
  -- Combine via Cauchy–Schwarz.
  have hK_le : ∑ pr, π pr * max (K pr) 0 ≤
      ((Real.log (T : ℝ)) ^ 2 + Real.log 2) / (2 * (p₀ - p_m)) := by
    have heq : ∑ pr, π pr * max (K pr) 0 = ∑ pr, π pr * K pr := Finset.sum_congr rfl fun pr _ => by
      by_cases hpos : 0 < π pr
      · have hle : pr.1 ≤ pr.2 := hπ_supp pr.1 pr.2 hpos
        have hKnn : 0 ≤ K pr := by
          have : (openCount pr.1 : ℝ) ≤ (openCount pr.2 : ℝ) := by exact_mod_cast openCount_le_of_le hle
          dsimp only [K]; linarith
        rw [max_eq_left hKnn]
      · have hz : π pr = 0 := le_antisymm (le_of_not_gt hpos) (hπ_nn pr); rw [hz, zero_mul, zero_mul]
    rw [heq]
    have h2 : ∑ pr, π pr * K pr = 2 * ∑ pr, π pr * ((openCount pr.2 : ℝ) - (openCount pr.1 : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [K]; ring
    rw [h2]
    have h1 := hchg_le.trans (div_le_div_of_nonneg_right hlog_bd (by linarith))
    have h2' : 2 * (((Real.log (T : ℝ)) ^ 2 + Real.log 2) / (4 * (p₀ - p_m))) =
        ((Real.log (T : ℝ)) ^ 2 + Real.log 2) / (2 * (p₀ - p_m)) := by field_simp; ring
    linarith
  have hlog_pos : 0 < (Real.log (T : ℝ)) ^ 2 + Real.log 2 := by
    linarith [sq_nonneg (Real.log (T : ℝ)), Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hsq : (3 * u * ((Box d s).card : ℝ)) ^ 2 ≤
      (((Real.log (T : ℝ)) ^ 2 + Real.log 2) / (2 * (p₀ - p_m))) * (∑ pr, π pr * Q pr) :=
    calc (3 * u * ((Box d s).card : ℝ)) ^ 2
        ≤ (∑ pr, π pr * M pr) ^ 2 := pow_le_pow_left₀ (by positivity) hM_ge 2
      _ ≤ (∑ pr, π pr * max (K pr) 0) * (∑ pr, π pr * Q pr) := hcs
      _ ≤ _ := mul_le_mul_of_nonneg_right hK_le (Finset.sum_nonneg fun pr _ => mul_nonneg (hπ_nn pr) (Nat.cast_nonneg _))
  calc 18 * (p₀ - p_m) * u ^ 2 * ((Box d s).card : ℝ) ^ 2 / ((Real.log (T : ℝ)) ^ 2 + Real.log 2)
      ≤ ∑ pr, π pr * Q pr := by
        rw [div_le_iff₀ hlog_pos]
        have h := (mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 2 * (p₀ - p_m)))
        have hsimp : (((Real.log (T : ℝ)) ^ 2 + Real.log 2) / (2 * (p₀ - p_m))) * (∑ pr, π pr * Q pr) *
            (2 * (p₀ - p_m)) = ((Real.log (T : ℝ)) ^ 2 + Real.log 2) * (∑ pr, π pr * Q pr) := by
          field_simp
        rw [hsimp] at h; linarith
    _ ≤ _ := hQ_le

/-! ### 2. Axial step extraction (`\eqref{step}`) -/

/-- Any graph isomorphism preserves two-point connectivity probabilities. -/
lemma fkEventProb_connRel_iso {V₁ E₁ V₂ E₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype E₁] [DecidableEq E₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype E₂] [DecidableEq E₂]
    {G₁ : FinGraph V₁ E₁} {G₂ : FinGraph V₂ E₂}
    {ξ₁ : Setoid V₁} {ξ₂ : Setoid V₂}
    (iso : FinGraphIso G₁ G₂ ξ₁ ξ₂)
    (p q : ℝ) (u v : V₁) :
    G₁.fkEventProb ξ₁ p q (fun ω => G₁.connRel ξ₁ ω u v) =
    G₂.fkEventProb ξ₂ p q (fun ω => G₂.connRel ξ₂ ω (iso.vertEquiv u) (iso.vertEquiv v)) := by
  classical
  rw [iso.fkEventProb_eq p q (fun ω => G₂.connRel ξ₂ ω (iso.vertEquiv u) (iso.vertEquiv v))]
  unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
  have hiff : G₁.connRel ξ₁ ω u v ↔ G₂.connRel ξ₂ (iso.pushCfg ω) (iso.vertEquiv u) (iso.vertEquiv v) := by
    constructor
    · have hlift : ∀ a b : V₁, G₁.connRel ξ₁ ω a b →
          G₂.connRel ξ₂ (iso.pushCfg ω) (iso.vertEquiv a) (iso.vertEquiv b) := by
        intro a b h; induction h with
        | rel a b hab =>
          rcases hab with hξ | ⟨e, he, hend⟩
          · exact Relation.EqvGen.rel _ _ (Or.inl ((iso.part_iff a b).mp hξ))
          · refine Relation.EqvGen.rel _ _ (Or.inr ⟨iso.edgeEquiv e, ?_, ?_⟩)
            · change ω (iso.edgeEquiv.symm (iso.edgeEquiv e)) = true
              rw [iso.edgeEquiv.symm_apply_apply]; exact he
            · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases iso.endpoints e with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1, h2⟩
              · exact Or.inr ⟨h1, h2⟩
              · exact Or.inr ⟨h1, h2⟩
              · exact Or.inl ⟨h1, h2⟩
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
      exact hlift u v
    · have hlift : ∀ a b : V₂, G₂.connRel ξ₂ (iso.pushCfg ω) a b →
          G₁.connRel ξ₁ ω (iso.vertEquiv.symm a) (iso.vertEquiv.symm b) := by
        intro a b h; induction h with
        | rel a b hab =>
          rcases hab with hξ | ⟨e, he, hend⟩
          · refine Relation.EqvGen.rel _ _ (Or.inl ((iso.part_iff _ _).mpr ?_))
            simpa only [Equiv.apply_symm_apply] using hξ
          · refine Relation.EqvGen.rel _ _ (Or.inr ⟨iso.edgeEquiv.symm e, he, ?_⟩)
            have hep := iso.endpoints (iso.edgeEquiv.symm e)
            rw [iso.edgeEquiv.apply_symm_apply] at hep
            rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hep with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨(iso.vertEquiv.symm_apply_eq.mpr h1).symm, (iso.vertEquiv.symm_apply_eq.mpr h2).symm⟩
            · exact Or.inr ⟨(iso.vertEquiv.symm_apply_eq.mpr h2).symm, (iso.vertEquiv.symm_apply_eq.mpr h1).symm⟩
            · exact Or.inr ⟨(iso.vertEquiv.symm_apply_eq.mpr h1).symm, (iso.vertEquiv.symm_apply_eq.mpr h2).symm⟩
            · exact Or.inl ⟨(iso.vertEquiv.symm_apply_eq.mpr h2).symm, (iso.vertEquiv.symm_apply_eq.mpr h1).symm⟩
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
      intro h; simpa only [Equiv.symm_apply_apply] using hlift _ _ h
  by_cases h : G₁.connRel ξ₁ ω u v
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hx => h (hiff.mpr hx))]

/-- Reflection through `0` along axis `j` is an automorphism of `regionGraph (Box d R)`
with free boundary conditions. -/
noncomputable def regionReflectBoxIso {d R : ℕ} (j : Fin d) :
    FinGraphIso (regionGraph (Box d R)) (regionGraph (Box d R)) freePartition freePartition := by
  have hrb : reflectRegion j 0 (Box d R) = Box d R := by
    ext w; rw [mem_reflectRegion_iff, mem_Box_iff, mem_Box_iff]; constructor <;> intro hw i
    · have := hw i; dsimp only [reflectSite] at this
      by_cases hi : i = j
      · subst hi; simp only [Function.update_self] at this ⊢; omega
      · simp only [Function.update_of_ne hi] at this ⊢; exact this
    · have := hw i; dsimp only [reflectSite]
      by_cases hi : i = j
      · subst hi; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hi]; exact this
  have hrb_v : ∀ w : Site d, w ∈ reflectRegion j 0 (Box d R) ↔ w ∈ Box d R := fun w => by rw [hrb]
  have hrb_e : ∀ e : LatticeEdge d, e ∈ inducedEdges (reflectRegion j 0 (Box d R)) ↔ e ∈ inducedEdges (Box d R) :=
    fun e => by rw [hrb]
  let iso0 := regionReflectFreeIso j 0 (Box d R)
  exact
    { vertEquiv :=
        { toFun := fun v => ⟨reflectSite j 0 v.1, (hrb_v _).mp (iso0.vertEquiv v).2⟩
          invFun := fun v => ⟨reflectSite j 0 v.1, (hrb_v _).mp (iso0.vertEquiv v).2⟩
          left_inv := fun v => Subtype.ext (reflectSite_invol j 0 v.1)
          right_inv := fun v => Subtype.ext (reflectSite_invol j 0 v.1) }
      edgeEquiv :=
        { toFun := fun e => ⟨(iso0.edgeEquiv e).1, (hrb_e _).mp (iso0.edgeEquiv e).2⟩
          invFun := fun e => iso0.edgeEquiv.symm ⟨e.1, (hrb_e _).mpr e.2⟩
          left_inv := fun e => iso0.edgeEquiv.symm_apply_apply e
          right_inv := fun e => Subtype.ext (congrArg (fun x : {e : LatticeEdge d // e ∈ inducedEdges (reflectRegion j 0 (Box d R))} => x.1)
            (iso0.edgeEquiv.apply_symm_apply ⟨e.1, (hrb_e _).mpr e.2⟩)) }
      endpoints := fun e => by
        rcases iso0.endpoints e with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨Subtype.ext (congrArg (fun x : {w : Site d // w ∈ reflectRegion j 0 (Box d R)} => x.1) h1),
                       Subtype.ext (congrArg (fun x : {w : Site d // w ∈ reflectRegion j 0 (Box d R)} => x.1) h2)⟩
        · right; exact ⟨Subtype.ext (congrArg (fun x : {w : Site d // w ∈ reflectRegion j 0 (Box d R)} => x.1) h1),
                        Subtype.ext (congrArg (fun x : {w : Site d // w ∈ reflectRegion j 0 (Box d R)} => x.1) h2)⟩
      part_iff := fun u v => ⟨fun h => by subst h; rfl, fun h => Subtype.ext (by
        have h' : reflectSite j 0 u.1 = reflectSite j 0 v.1 := congrArg Subtype.val h
        have := congrArg (reflectSite j 0) h'
        simpa only [reflectSite_invol] using this)⟩ }

/-- **§3 Axial step extraction (`\eqref{step}`)**: -/
theorem deficit_axial_step {d s T : ℕ} (hd : 0 < d) (hsT : s ≤ T)
    {p_m p₀ q : ℝ} (hpm0 : 0 < p_m) (hpm0_lt : p_m < p₀) (hp01 : p₀ < 1) (hq : 1 ≤ q)
    (hdef : Real.exp (-(Real.log (T : ℝ)) ^ 2) < infDeficitProb d s T (theta d p_m q / 4) p₀ q)
    {ρ : ℕ}
    (hclose : ((2 * ρ + 1 : ℝ) ^ d) / ((Box d s).card : ℝ) ≤
      (9 * (p₀ - p_m) * (theta d p_m q / 4) ^ 2) / ((Real.log (T : ℝ)) ^ 2 + Real.log 2)) :
    ∃ L_s : ℕ, 2 * ρ ≤ L_s ∧ L_s ≤ 4 * s ∧
      ∀ (j : Fin d) (sgn : Bool),
        let target := Function.update (0 : Site d) j (if sgn then (L_s : ℤ) else -(L_s : ℤ))
        ∃ ht : target ∈ Box d (6 * T),
          (9 * (p₀ - p_m) * (theta d p_m q / 4) ^ 2 / ((Real.log (T : ℝ)) ^ 2 + Real.log 2)) ^ 2 ≤
          (regionGraph (Box d (6 * T))).fkEventProb freePartition p₀ q
            (fun ω => (regionGraph (Box d (6 * T))).connRel freePartition ω
              ⟨0, zero_mem_Box d (6 * T)⟩ ⟨target, ht⟩) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hp00 : 0 < p₀ := lt_trans hpm0 hpm0_lt
  have hBs_pos : (0 : ℝ) < ((Box d s).card : ℝ) := by
    exact_mod_cast (show 0 < (Box d s).card by rw [card_Box]; positivity)
  have hlog_pos : 0 < (Real.log (T : ℝ)) ^ 2 + Real.log 2 := by
    linarith [sq_nonneg (Real.log (T : ℝ)), Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  by_cases hθ0 : theta d p_m q = 0
  · exfalso
    rw [hθ0] at hclose
    have h0 : 0 < (2 * ρ + 1 : ℝ) ^ d / ((Box d s).card : ℝ) := by positivity
    simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hclose
    linarith
  have hθ_pos : 0 < theta d p_m q :=
    lt_of_le_of_ne (theta_nonneg d hpm0.le (hpm0_lt.trans hp01).le hq) (Ne.symm hθ0)
  let c₀ : ℝ := 18 * (p₀ - p_m) * (theta d p_m q / 4) ^ 2 / ((Real.log (T : ℝ)) ^ 2 + Real.log 2)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hpair := deficit_pair_sum_lower hsT hpm0 hpm0_lt hp01 hq hdef
  let GT := regionGraph (Box d T)
  let Bs := (Box d s).attach
  let far (x y : {w : Site d // w ∈ Box d s}) : Prop := ∃ i : Fin d, (ρ : ℤ) ≤ |x.1 i - y.1 i|
  have hclose_sum : ∑ x ∈ Bs, ∑ y ∈ Bs,
      (if ¬ far x y then GT.fkEventProb freePartition p₀ q
        (fun ω => GT.connRel freePartition ω ⟨x.1, Box_subset_Box_lat hsT x.2⟩
          ⟨y.1, Box_subset_Box_lat hsT y.2⟩) else 0) ≤
      ((Box d s).card : ℝ) * (2 * ρ + 1 : ℝ) ^ d := by
    calc _ ≤ ∑ x ∈ Bs, ∑ y ∈ Bs, (if ¬ far x y then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
            by_cases hf : ¬ far x y
            · rw [ite_eq_left hf, ite_eq_left hf]; exact GT.fkEventProb_le_one _ hp00.le hp01.le hq0 _
            · rw [ite_eq_right hf, ite_eq_right hf]
      _ ≤ ∑ _x ∈ Bs, ((Box d ρ).card : ℝ) := Finset.sum_le_sum fun x _ => by
          rw [Finset.sum_boole]
          have hsub : (Bs.filter fun y => ¬ far x y).image (fun y => y.1 - x.1) ⊆ Box d ρ := by
            intro w hw; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
            have hnf : ∀ i : Fin d, |x.1 i - y.1 i| < (ρ : ℤ) := fun i =>
              lt_of_not_ge fun hi => (Finset.mem_filter.mp hy).2 ⟨i, hi⟩
            refine mem_Box_iff.mpr fun i => ?_
            have := abs_lt.mp (hnf i); simp only [Pi.sub_apply]; omega
          have hinj : Function.Injective (fun y : {w : Site d // w ∈ Box d s} => y.1 - x.1) :=
            fun a b h => Subtype.ext (funext fun i => by
              have := congrFun h i; simp only [Pi.sub_apply] at this; omega)
          exact_mod_cast (Finset.card_image_of_injective _ hinj).symm.le.trans (Finset.card_le_card hsub)
      _ = ((Box d s).card : ℝ) * (2 * ρ + 1 : ℝ) ^ d := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, card_Box, card_Box]; push_cast; ring
  have hfar_sum : (c₀ / 2) * ((Box d s).card : ℝ) ^ 2 ≤
      ∑ x ∈ Bs, ∑ y ∈ Bs,
        (if far x y then GT.fkEventProb freePartition p₀ q
          (fun ω => GT.connRel freePartition ω ⟨x.1, Box_subset_Box_lat hsT x.2⟩
            ⟨y.1, Box_subset_Box_lat hsT y.2⟩) else 0) := by
    have hsplit : ∑ x ∈ Bs, ∑ y ∈ Bs,
          GT.fkEventProb freePartition p₀ q
            (fun ω => GT.connRel freePartition ω ⟨x.1, Box_subset_Box_lat hsT x.2⟩
              ⟨y.1, Box_subset_Box_lat hsT y.2⟩) =
        (∑ x ∈ Bs, ∑ y ∈ Bs, if far x y then GT.fkEventProb freePartition p₀ q
          (fun ω => GT.connRel freePartition ω ⟨x.1, Box_subset_Box_lat hsT x.2⟩
            ⟨y.1, Box_subset_Box_lat hsT y.2⟩) else 0) +
        (∑ x ∈ Bs, ∑ y ∈ Bs, if ¬ far x y then GT.fkEventProb freePartition p₀ q
          (fun ω => GT.connRel freePartition ω ⟨x.1, Box_subset_Box_lat hsT x.2⟩
            ⟨y.1, Box_subset_Box_lat hsT y.2⟩) else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    have hclose' : ((Box d s).card : ℝ) * (2 * ρ + 1 : ℝ) ^ d ≤ (c₀ / 2) * ((Box d s).card : ℝ) ^ 2 := by
      have h1 := (div_le_iff₀ hBs_pos).mp hclose
      have h2 : c₀ / 2 = 9 * (p₀ - p_m) * (theta d p_m q / 4) ^ 2 / ((Real.log (T : ℝ)) ^ 2 + Real.log 2) := by
        dsimp only [c₀]; ring
      rw [h2]; nlinarith
    have hpair' : c₀ * ((Box d s).card : ℝ) ^ 2 ≤
        ∑ x ∈ Bs, ∑ y ∈ Bs, GT.fkEventProb freePartition p₀ q
          (fun ω => GT.connRel freePartition ω ⟨x.1, Box_subset_Box_lat hsT x.2⟩
            ⟨y.1, Box_subset_Box_lat hsT y.2⟩) := by
      have heq : c₀ * ((Box d s).card : ℝ) ^ 2 =
          18 * (p₀ - p_m) * (theta d p_m q / 4) ^ 2 * ((Box d s).card : ℝ) ^ 2 / ((Real.log (T : ℝ)) ^ 2 + Real.log 2) := by
        dsimp only [c₀]; ring
      rw [heq]; exact hpair
    linarith
  have hex_pair : ∃ x ∈ Bs, ∃ y ∈ Bs, far x y ∧
      c₀ / 2 ≤ GT.fkEventProb freePartition p₀ q
        (fun ω => GT.connRel freePartition ω ⟨x.1, Box_subset_Box_lat hsT x.2⟩
          ⟨y.1, Box_subset_Box_lat hsT y.2⟩) := by
    by_contra hno; push Not at hno
    have hle_pt : ∀ x ∈ Bs, ∀ y ∈ Bs,
        (if far x y then GT.fkEventProb freePartition p₀ q
          (fun ω => GT.connRel freePartition ω ⟨x.1, Box_subset_Box_lat hsT x.2⟩
            ⟨y.1, Box_subset_Box_lat hsT y.2⟩) else 0) ≤ c₀ / 2 := fun x hx y hy => by
      by_cases hf : far x y
      · rw [ite_eq_left hf]; exact (hno x hx y hy hf).le
      · rw [ite_eq_right hf]; linarith
    have h0_mem : (⟨0, zero_mem_Box d s⟩ : {w : Site d // w ∈ Box d s}) ∈ Bs := Finset.mem_attach _ _
    have hlt_0 : (if far ⟨0, zero_mem_Box d s⟩ ⟨0, zero_mem_Box d s⟩ then
          GT.fkEventProb freePartition p₀ q
            (fun ω => GT.connRel freePartition ω ⟨0, Box_subset_Box_lat hsT (zero_mem_Box d s)⟩
              ⟨0, Box_subset_Box_lat hsT (zero_mem_Box d s)⟩) else 0) < c₀ / 2 := by
      by_cases hf : far ⟨0, zero_mem_Box d s⟩ ⟨0, zero_mem_Box d s⟩
      · rw [ite_eq_left hf]; exact hno _ h0_mem _ h0_mem hf
      · rw [ite_eq_right hf]; linarith
    have hlt_sum : ∑ x ∈ Bs, ∑ y ∈ Bs,
        (if far x y then GT.fkEventProb freePartition p₀ q
          (fun ω => GT.connRel freePartition ω ⟨x.1, Box_subset_Box_lat hsT x.2⟩
            ⟨y.1, Box_subset_Box_lat hsT y.2⟩) else 0) <
        ∑ _x ∈ Bs, ∑ _y ∈ Bs, (c₀ / 2) :=
      Finset.sum_lt_sum (fun x hx => Finset.sum_le_sum fun y hy => hle_pt x hx y hy)
        ⟨_, h0_mem, Finset.sum_lt_sum (fun y hy => hle_pt _ h0_mem y hy) ⟨_, h0_mem, hlt_0⟩⟩
    have hconst_eq : ∑ _x ∈ Bs, ∑ _y ∈ Bs, (c₀ / 2) = (c₀ / 2) * ((Box d s).card : ℝ) ^ 2 := by
      rw [Finset.sum_const, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, nsmul_eq_mul]; ring
    linarith
  obtain ⟨x, _, y, _, hfar_xy, hprob_xy⟩ := hex_pair
  have hne_fin : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
    (fun i => (y.1 i - x.1 i).natAbs) hne_fin
  let m : ℕ := (y.1 i₀ - x.1 i₀).natAbs
  have hm_ge : ρ ≤ m := by
    obtain ⟨i, hi⟩ := hfar_xy
    have h1 : ρ ≤ (y.1 i - x.1 i).natAbs := by
      have hi' : (ρ : ℤ) ≤ |y.1 i - x.1 i| := by rwa [abs_sub_comm] at hi
      rw [← Int.natCast_natAbs] at hi'; exact_mod_cast hi'
    exact h1.trans (hi₀_max i (Finset.mem_univ i))
  have hm_le : m ≤ 2 * s := by
    have h1 := mem_Box_iff.mp x.2 i₀; have h2 := mem_Box_iff.mp y.2 i₀; omega
  refine ⟨2 * m, by omega, by omega, fun j sgn => ?_⟩
  let Λ₁ := translateRegion (-x.1) (Box d T)
  have hΛ₁_sub : Λ₁ ⊆ Box d (6 * T) := fun w hw => by
    rw [mem_translateRegion_iff] at hw; refine mem_Box_iff.mpr fun i => ?_
    have h1 := mem_Box_iff.mp hw i; have h2 := mem_Box_iff.mp x.2 i
    simp only [Pi.sub_apply, Pi.neg_apply] at h1; omega
  have h0_in : (0 : Site d) ∈ Λ₁ := by
    rw [mem_translateRegion_iff]; simpa using Box_subset_Box_lat hsT x.2
  have hδ_in : y.1 - x.1 ∈ Λ₁ := by
    rw [mem_translateRegion_iff]; simpa [sub_eq_add_neg, add_assoc] using Box_subset_Box_lat hsT y.2
  have hΛ₂_sub : reflectRegion i₀ (y.1 i₀ - x.1 i₀) Λ₁ ⊆ Box d (6 * T) := fun w hw => by
    rw [mem_reflectRegion_iff, mem_translateRegion_iff] at hw
    refine mem_Box_iff.mpr fun i => ?_
    have h1 := mem_Box_iff.mp hw i; have h2 := mem_Box_iff.mp x.2 i; have h3 := mem_Box_iff.mp y.2 i
    dsimp only [reflectSite] at h1; simp only [Pi.sub_apply, Pi.neg_apply] at h1
    by_cases hi : i = i₀
    · subst hi; simp only [Function.update_self] at h1; omega
    · simp only [Function.update_of_ne hi] at h1; omega
  have htr_eq : GT.fkEventProb freePartition p₀ q
      (fun ω => GT.connRel freePartition ω ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ⟨y.1, Box_subset_Box_lat hsT y.2⟩) =
      (regionGraph Λ₁).fkEventProb freePartition p₀ q
        (fun ω => (regionGraph Λ₁).connRel freePartition ω ⟨0, h0_in⟩ ⟨y.1 - x.1, hδ_in⟩) := by
    have h := fkEventProb_connRel_iso (regionTranslateIso (-x.1) (Box d T) false) p₀ q
      ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ⟨y.1, Box_subset_Box_lat hsT y.2⟩
    have hv1 : (regionTranslateIso (-x.1) (Box d T) false).vertEquiv ⟨x.1, Box_subset_Box_lat hsT x.2⟩ = ⟨0, h0_in⟩ :=
      Subtype.ext (by simp [regionTranslateIso])
    have hv2 : (regionTranslateIso (-x.1) (Box d T) false).vertEquiv ⟨y.1, Box_subset_Box_lat hsT y.2⟩ = ⟨y.1 - x.1, hδ_in⟩ :=
      Subtype.ext (by simp [regionTranslateIso, sub_eq_add_neg, add_comm])
    rw [hv1, hv2] at h
    exact h
  have hdbl := free_axial_double_step i₀ hΛ₁_sub h0_in hδ_in hΛ₂_sub hp00 hp01 hq
  let reflPt : Site d := reflectSite i₀ (y.1 i₀ - x.1 i₀) 0
  have hrefl_eq : reflPt = Function.update (0 : Site d) i₀ (2 * (y.1 i₀ - x.1 i₀)) := by
    funext i; dsimp only [reflPt, reflectSite]
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  have hrefl_mem : reflPt ∈ Box d (6 * T) :=
    hΛ₂_sub (mem_reflectRegion_iff.mpr (by simpa [reflPt, reflectSite_invol] using h0_in))
  let target : Site d := Function.update (0 : Site d) j (if sgn then ((2 * m : ℕ) : ℤ) else -((2 * m : ℕ) : ℤ))
  have ht_mem : target ∈ Box d (6 * T) := mem_Box_iff.mpr fun i => by
    dsimp only [target]; by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; split_ifs <;> omega
    · simp only [Function.update_of_ne hi, Pi.zero_apply]; omega
  let swapped : Site d := swapSite i₀ j reflPt
  have hsw_mem : swapped ∈ Box d (6 * T) := (swapSite_mem_Box i₀ j).mp hrefl_mem
  have hswap_prob : (regionGraph (Box d (6 * T))).fkEventProb freePartition p₀ q
      (fun ω => (regionGraph (Box d (6 * T))).connRel freePartition ω ⟨0, zero_mem_Box d (6 * T)⟩ ⟨reflPt, hrefl_mem⟩) =
      (regionGraph (Box d (6 * T))).fkEventProb freePartition p₀ q
      (fun ω => (regionGraph (Box d (6 * T))).connRel freePartition ω ⟨0, zero_mem_Box d (6 * T)⟩ ⟨swapped, hsw_mem⟩) := by
    have h := fkEventProb_connRel_iso (regionPermFreeIso i₀ j (Box d (6 * T)) (fun _ => swapSite_mem_Box i₀ j)) p₀ q
      ⟨0, zero_mem_Box d (6 * T)⟩ ⟨reflPt, hrefl_mem⟩
    have hv0 : (regionPermFreeIso i₀ j (Box d (6 * T)) (fun _ => swapSite_mem_Box i₀ j)).vertEquiv ⟨0, zero_mem_Box d (6 * T)⟩ =
        ⟨0, zero_mem_Box d (6 * T)⟩ := Subtype.ext (by funext i; rfl)
    have hvr : (regionPermFreeIso i₀ j (Box d (6 * T)) (fun _ => swapSite_mem_Box i₀ j)).vertEquiv ⟨reflPt, hrefl_mem⟩ =
        ⟨swapped, hsw_mem⟩ := Subtype.ext rfl
    rw [hv0, hvr] at h
    exact h
  have hsw_val : swapped = Function.update (0 : Site d) j (2 * (y.1 i₀ - x.1 i₀)) := by
    funext i; dsimp only [swapped, swapSite]; rw [hrefl_eq]
    by_cases h1 : i = j
    · subst h1; simp [Equiv.swap_apply_right]
    · by_cases h2 : i = i₀
      · subst h2; rw [Equiv.swap_apply_left, Function.update_of_ne h1, Function.update_of_ne (Ne.symm h1)]; rfl
      · rw [Equiv.swap_apply_of_ne_of_ne h2 h1, Function.update_of_ne h2, Function.update_of_ne h1]
  have hsym_eq : (regionGraph (Box d (6 * T))).fkEventProb freePartition p₀ q
      (fun ω => (regionGraph (Box d (6 * T))).connRel freePartition ω ⟨0, zero_mem_Box d (6 * T)⟩ ⟨swapped, hsw_mem⟩) =
      (regionGraph (Box d (6 * T))).fkEventProb freePartition p₀ q
      (fun ω => (regionGraph (Box d (6 * T))).connRel freePartition ω ⟨0, zero_mem_Box d (6 * T)⟩ ⟨target, ht_mem⟩) := by
    by_cases heq_t : swapped = target
    · congr 1; funext ω; congr 1; exact Subtype.ext heq_t
    · have hm_int : (y.1 i₀ - x.1 i₀) = (m : ℤ) ∨ (y.1 i₀ - x.1 i₀) = -(m : ℤ) := Int.natAbs_eq (y.1 i₀ - x.1 i₀)
      have hrefl_t : reflectSite j 0 swapped = target := by
        funext i; dsimp only [reflectSite]; rw [hsw_val]; dsimp only [target]
        by_cases hi : i = j
        · subst hi; simp only [Function.update_self]
          have hne_sw : 2 * (y.1 i₀ - x.1 i₀) ≠ if sgn then ((2 * m : ℕ) : ℤ) else -((2 * m : ℕ) : ℤ) := by
            intro h; apply heq_t; rw [hsw_val]; dsimp only [target]; rw [h]
          rcases hm_int with hm' | hm' <;> cases sgn <;> simp_all
        · simp [Function.update_of_ne hi]
      let iso : FinGraphIso (regionGraph (Box d (6 * T))) (regionGraph (Box d (6 * T))) freePartition freePartition :=
        regionReflectBoxIso j
      have h0_eq : reflectSite j 0 (0 : Site d) = 0 := by
        funext i; dsimp only [reflectSite]
        by_cases hi : i = j
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      have h := fkEventProb_connRel_iso iso p₀ q ⟨0, zero_mem_Box d (6 * T)⟩ ⟨swapped, hsw_mem⟩
      have hv0 : iso.vertEquiv ⟨0, zero_mem_Box d (6 * T)⟩ = ⟨0, zero_mem_Box d (6 * T)⟩ := Subtype.ext h0_eq
      have hvs : iso.vertEquiv ⟨swapped, hsw_mem⟩ = ⟨target, ht_mem⟩ := Subtype.ext hrefl_t
      rw [hv0, hvs] at h
      exact h
  refine ⟨ht_mem, ?_⟩
  rw [← hsym_eq, ← hswap_prob]
  have hsq_le : (c₀ / 2) ^ 2 ≤ ((regionGraph Λ₁).fkEventProb freePartition p₀ q
      (fun ω => (regionGraph Λ₁).connRel freePartition ω ⟨0, h0_in⟩ ⟨y.1 - x.1, hδ_in⟩)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (htr_eq ▸ hprob_xy) 2
  have hc₀_eq : c₀ / 2 = 9 * (p₀ - p_m) * (theta d p_m q / 4) ^ 2 / ((Real.log (T : ℝ)) ^ 2 + Real.log 2) := by
    dsimp only [c₀]; ring
  rw [← hc₀_eq]; exact hsq_le.trans hdbl

/-! ### 3. §4 Scale-ratio dichotomy: `r(N) ≤ N^(2ε) r(T)` -/

/-- **§4 scale-ratio lemma**: for any `0 < ε < 1/4` and any `N₀ : ℕ`, there exists `N ≥ N₀`
such that with `T = ⌊N^(1-ε)⌋`, `r(N) ≤ N^(2ε) * r(T)`. -/
theorem exists_good_r_ratio (d : ℕ) (a u p₀ q ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧
      let T : ℕ := ⌊(N : ℝ) ^ (1 - ε)⌋₊
      (rScale d a u p₀ q N : ℝ) ≤ (N : ℝ) ^ (2 * ε) * (rScale d a u p₀ q T : ℝ) := by
  by_contra hall; push Not at hall
  let M_th : ℕ := max (max N₀ 16) (Nat.ceil ((8 : ℝ) ^ (1 / ε)))
  have hbase_bad : ∀ N : ℕ, M_th ≤ N →
      (rScale d a u p₀ q N : ℝ) > (N : ℝ) ^ (2 * ε) * (rScale d a u p₀ q ⌊(N : ℝ) ^ (1 - ε)⌋₊ : ℝ) :=
    fun N hN => lt_of_not_ge (hall N (((le_max_left _ _).trans (le_max_left _ _)).trans hN))
  have hlow_pos : ∀ k : ℕ, 1 ≤ k → 1 ≤ rScale d a u p₀ q k := by
    intro k hk1; unfold rScale; dsimp only
    let := Classical.propDecidable
    split_ifs with h
    · have hm := Finset.min'_mem _ h; simp only [Finset.mem_filter] at hm
      exact (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk1) _)).trans_le hm.2.1
    · exact Nat.le_add_left 1 _
  let c₀ : ℝ := ((M_th : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hM_ge16 : 16 ≤ M_th := (le_max_right N₀ 16).trans (le_max_left _ _)
  have hc₀_pos : 0 < c₀ := by
    have hM_pos : (0 : ℝ) < (M_th : ℝ) := by exact_mod_cast (show 0 < M_th by omega)
    positivity
  have hgrow : ∀ N : ℕ, 1 ≤ N → c₀ * (N : ℝ) ^ (3 / 2 : ℝ) ≤ (rScale d a u p₀ q N : ℝ) := by
    intro N; induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN1
      by_cases hsmall : N < M_th
      · have hr1 : (1 : ℝ) ≤ (rScale d a u p₀ q N : ℝ) := by exact_mod_cast hlow_pos N hN1
        have hle : c₀ * (N : ℝ) ^ (3 / 2 : ℝ) ≤ 1 := by
          dsimp only [c₀]
          rw [inv_mul_le_iff₀ (by
            have hM_pos : (0 : ℝ) < (M_th : ℝ) := by exact_mod_cast (show 0 < M_th by omega)
            positivity), mul_one]
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsmall.le) (by norm_num)
        linarith
      · push Not at hsmall
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
        let T : ℕ := ⌊(N : ℝ) ^ (1 - ε)⌋₊
        have hN_ge16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hM_ge16.trans hsmall)
        have hN_ge8 : (8 : ℝ) ^ (1 / ε) ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hsmall))
        have h2_le : (2 : ℝ) ≤ (N : ℝ) ^ (1 - ε) := by
          have h1 : (2 : ℝ) ≤ (16 : ℝ) ^ (3 / 4 : ℝ) := by
            have h16 : (16 : ℝ) ^ (3 / 4 : ℝ) = (8 : ℝ) := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num
            rw [h16]; norm_num
          exact h1.trans ((Real.rpow_le_rpow (by norm_num) hN_ge16 (by norm_num)).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
        have hT_ge_half : (N : ℝ) ^ (1 - ε) / 2 ≤ (T : ℝ) := by
          have hfl : (N : ℝ) ^ (1 - ε) - 1 < (T : ℝ) := Nat.sub_one_lt_floor _
          linarith
        have hT_ge1 : 1 ≤ T := by
          have : (1 : ℝ) ≤ (T : ℝ) := by linarith [hT_ge_half, h2_le]
          exact_mod_cast this
        have hT_lt_N : T < N := by
          have hlt : (N : ℝ) ^ (1 - ε) < (N : ℝ) := by
            calc (N : ℝ) ^ (1 - ε) < (N : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
              _ = (N : ℝ) := Real.rpow_one _
          have : (T : ℝ) < (N : ℝ) := (Nat.floor_le (by positivity)).trans_lt hlt
          exact_mod_cast this
        have hih := ih T hT_lt_N hT_ge1
        have hbad := hbase_bad N hsmall
        have hpow_gain : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (N : ℝ) ^ (ε / 2) := by
          have h8 : (8 : ℝ) ≤ (N : ℝ) ^ ε := by
            have := Real.rpow_le_rpow (by positivity) hN_ge8 hε0.le
            rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε0.ne', Real.rpow_one] at this
          calc (2 : ℝ) ^ (3 / 2 : ℝ) = (8 : ℝ) ^ (1 / 2 : ℝ) := by
                rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ ((N : ℝ) ^ ε) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h8 (by norm_num)
            _ = (N : ℝ) ^ (ε / 2) := by rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
        have hT_pow : (N : ℝ) ^ ((1 - ε) * (3 / 2)) / (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (T : ℝ) ^ (3 / 2 : ℝ) := by
          calc _ = ((N : ℝ) ^ (1 - ε) / 2) ^ (3 / 2 : ℝ) := by
                rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hN_pos.le]
            _ ≤ (T : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hT_ge_half (by norm_num)
        have hcomb : (N : ℝ) ^ (3 / 2 : ℝ) ≤ (N : ℝ) ^ (2 * ε) * (T : ℝ) ^ (3 / 2 : ℝ) := by
          calc (N : ℝ) ^ (3 / 2 : ℝ)
              = (N : ℝ) ^ (2 * ε) * ((N : ℝ) ^ ((1 - ε) * (3 / 2)) / (N : ℝ) ^ (ε / 2)) := by
                rw [← mul_div_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]; congr 1; ring
            _ ≤ (N : ℝ) ^ (2 * ε) * ((N : ℝ) ^ ((1 - ε) * (3 / 2)) / (2 : ℝ) ^ (3 / 2 : ℝ)) := by
                gcongr
            _ ≤ (N : ℝ) ^ (2 * ε) * (T : ℝ) ^ (3 / 2 : ℝ) := by gcongr
        calc c₀ * (N : ℝ) ^ (3 / 2 : ℝ)
            ≤ c₀ * ((N : ℝ) ^ (2 * ε) * (T : ℝ) ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hcomb hc₀_pos.le
          _ = (N : ℝ) ^ (2 * ε) * (c₀ * (T : ℝ) ^ (3 / 2 : ℝ)) := by ring
          _ ≤ (N : ℝ) ^ (2 * ε) * (rScale d a u p₀ q T : ℝ) := mul_le_mul_of_nonneg_left hih (by positivity)
          _ ≤ (rScale d a u p₀ q N : ℝ) := hbad.le
  let N_bad : ℕ := max M_th (Nat.ceil ((c₀⁻¹) ^ (2 : ℕ)) + 4)
  have hNb_ge16 : 16 ≤ N_bad := hM_ge16.trans (le_max_left M_th _)
  have hNb_ge1 : 1 ≤ N_bad := by omega
  have h1 := hgrow N_bad hNb_ge1
  have h2 : (rScale d a u p₀ q N_bad : ℝ) ≤ (N_bad : ℝ) := by
    have hr := rScale_le_half_succ d a u p₀ q N_bad
    have : N_bad / 2 + 1 ≤ N_bad := by omega
    exact_mod_cast (hr.trans this)
  have h3 : (N_bad : ℝ) < c₀ * (N_bad : ℝ) ^ (3 / 2 : ℝ) := by
    have hNb_pos : (0 : ℝ) < (N_bad : ℝ) := by exact_mod_cast hNb_ge1
    have hsq : c₀⁻¹ ^ (2 : ℕ) < (N_bad : ℝ) := by
      have := Nat.le_ceil (c₀⁻¹ ^ (2 : ℕ))
      have h4 : (Nat.ceil (c₀⁻¹ ^ (2 : ℕ)) : ℝ) + 4 ≤ (N_bad : ℝ) := by
        exact_mod_cast (le_max_right M_th _)
      linarith
    have hsqrt : c₀⁻¹ < (N_bad : ℝ) ^ (1 / 2 : ℝ) := by
      calc c₀⁻¹ = (c₀⁻¹ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ < (N_bad : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow (by positivity) hsq (by norm_num)
    have hmul : (1 : ℝ) < c₀ * (N_bad : ℝ) ^ (1 / 2 : ℝ) := by
      have := mul_lt_mul_of_pos_left hsqrt hc₀_pos
      rwa [mul_inv_cancel₀ hc₀_pos.ne'] at this
    calc (N_bad : ℝ) = 1 * (N_bad : ℝ) := (one_mul _).symm
      _ < (c₀ * (N_bad : ℝ) ^ (1 / 2 : ℝ)) * (N_bad : ℝ) := mul_lt_mul_of_pos_right hmul hNb_pos
      _ = c₀ * (N_bad : ℝ) ^ (3 / 2 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add_one hNb_pos.ne']; norm_num
  linarith

end FkSlab
