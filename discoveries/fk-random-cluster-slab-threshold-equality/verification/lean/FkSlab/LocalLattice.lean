import FkSlab.LatticeExtra

/-!
# Local Lattice Estimates (§2 of `proof.tex`, Part 1)

This module proves the lattice-level ingredients of Lemma `local`:
1. Coordinate-permutation isomorphism `regionPermFreeIso` and 1D Markov helper
   `exists_param_le_avg_integral`.
2. **Uniform local sandwich comparison** (`fk_box_sandwich_event_diff`,
   `fk_box_sandwich_expect_diff`): any two FK measures on domains containing `B_r + B_S`
   agree on events supported in `B_r` up to `|E(B_r)| * Δ_S(p)`.
3. **Free connection lower bound** (`free_box_conn_lower`): in free `B_R` (`R = C * k^d`),
   any two vertices `x, y ∈ B_k` are connected with probability `≥ c * k^{-2d(d-1)}`
   uniformly on any compact interval `[p_a, p_b] ⊂ (pc, 1)`.
4. **Integrated two-arm bound** (`eventU`, `fk_integrated_U_bound`):
   `∫ t in p_a..p_b, φ^1_{B_{N_ext}, t, q}(U(k, n)) ≤ C * k^{3d^2} / n` uniformly in `N_ext ≥ n`.
-/

namespace FkSlab

open FinGraph

/-! ### 1. Coordinate Permutation Isomorphism & 1D Markov -/

/-- Swap two coordinates `i, j : Fin d` of a lattice site. -/
def swapSite {d : ℕ} (i j : Fin d) (x : Site d) : Site d :=
  fun k => x (Equiv.swap i j k)

lemma swapSite_invol {d : ℕ} (i j : Fin d) (x : Site d) :
    swapSite i j (swapSite i j x) = x := by
  funext k; dsimp only [swapSite]; rw [Equiv.swap_apply_self]

lemma swapSite_stepPos {d : ℕ} (i j : Fin d) (x : Site d) (l : Fin d) :
    swapSite i j (stepPos x l) = stepPos (swapSite i j x) (Equiv.swap i j l) := by
  funext k; dsimp only [swapSite, stepPos]
  by_cases h : Equiv.swap i j k = l
  · have h' : k = Equiv.swap i j l := by rw [← h, Equiv.swap_apply_self]
    rw [h, h', Function.update_self, Function.update_self, Equiv.swap_apply_self]
  · have h' : k ≠ Equiv.swap i j l := fun hk => h (by rw [hk, Equiv.swap_apply_self])
    simp only [Function.update_of_ne h, Function.update_of_ne h', swapSite]

/-- Free-BC graph isomorphism induced by swapping coordinates `i, j` on a symmetric region. -/
def regionPermFreeIso {d : ℕ} (i j : Fin d) (Λ : Finset (Site d))
    (hsym : ∀ x, x ∈ Λ ↔ swapSite i j x ∈ Λ) :
    FinGraphIso (regionGraph Λ) (regionGraph Λ) freePartition freePartition where
  vertEquiv :=
    { toFun := fun x => ⟨swapSite i j x.1, (hsym x.1).mp x.2⟩
      invFun := fun x => ⟨swapSite i j x.1, by
        have := (hsym (swapSite i j x.1)).mpr; rw [swapSite_invol] at this; exact this x.2⟩
      left_inv := fun x => Subtype.ext (swapSite_invol i j x.1)
      right_inv := fun x => Subtype.ext (swapSite_invol i j x.1) }
  edgeEquiv :=
    { toFun := fun e => ⟨(swapSite i j e.1.1, Equiv.swap i j e.1.2), by
        have he := e.2; unfold inducedEdges at he ⊢
        rcases Finset.mem_filter.mp he with ⟨hp, hd'⟩
        rcases Finset.mem_product.mp hp with ⟨h1, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hsym _).mp h1, Finset.mem_univ _⟩,
          by rw [← swapSite_stepPos]; exact (hsym _).mp hd'⟩⟩
      invFun := fun e => ⟨(swapSite i j e.1.1, Equiv.swap i j e.1.2), by
        have he := e.2; unfold inducedEdges at he ⊢
        rcases Finset.mem_filter.mp he with ⟨hp, hd'⟩
        rcases Finset.mem_product.mp hp with ⟨h1, _⟩
        have hs1 : swapSite i j e.1.1 ∈ Λ := by
          have := (hsym (swapSite i j e.1.1)).mpr; rw [swapSite_invol] at this; exact this h1
        have hsd : stepPos (swapSite i j e.1.1) (Equiv.swap i j e.1.2) ∈ Λ := by
          rw [← swapSite_stepPos]
          have := (hsym (swapSite i j (stepPos e.1.1 e.1.2))).mpr; rw [swapSite_invol] at this; exact this hd'
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs1, Finset.mem_univ _⟩, hsd⟩⟩
      left_inv := fun e => Subtype.ext (Prod.ext (swapSite_invol i j e.1.1) (Equiv.swap_apply_self i j e.1.2))
      right_inv := fun e => Subtype.ext (Prod.ext (swapSite_invol i j e.1.1) (Equiv.swap_apply_self i j e.1.2)) }
  part_iff := fun u v => by
    change u = v ↔ _
    exact ⟨fun h => by rw [h], fun h => Subtype.ext (by
      have hv := congrArg (fun z => z.val) h
      have := congrArg (swapSite i j) hv; simpa [swapSite_invol] using this)⟩
  endpoints := fun e => Or.inl ⟨rfl, Subtype.ext (swapSite_stepPos i j e.1.1 e.1.2).symm⟩

lemma swapSite_mem_Box {d n : ℕ} (i j : Fin d) {x : Site d} :
    x ∈ Box d n ↔ swapSite i j x ∈ Box d n := by
  simp only [mem_Box_iff, swapSite]
  exact ⟨fun h k => h _, fun h k => by simpa [Equiv.swap_apply_self] using h (Equiv.swap i j k)⟩

/-- **1D Markov on a continuous function**: if `f` is continuous on `[a, b]` (`a < b`) and
`∫ t in a..b, f t ≤ B`, then there exists `t ∈ [a, b]` with `f t ≤ B / (b - a)`. -/
lemma exists_param_le_avg_integral {a b B : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hint : ∫ t in a..b, f t ≤ B) :
    ∃ t ∈ Set.Icc a b, f t ≤ B / (b - a) := by
  by_contra h
  push_neg at h
  have hgt : ∀ t ∈ Set.Icc a b, B / (b - a) < f t := h
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  have hlt : B / (b - a) < f t₀ := hgt t₀ ht₀
  have hlow : (b - a) * f t₀ ≤ ∫ t in a..b, f t := by
    calc (b - a) * f t₀
        = ∫ _t in a..b, f t₀ := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ t in a..b, f t :=
          intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
            (hf.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le)
            fun t ht => hmin ht
  have hmul : B < (b - a) * f t₀ := by
    have hpos : 0 < b - a := sub_pos.mpr hab
    exact (div_lt_iff₀ hpos).mp hlt |>.trans_eq (mul_comm _ _)
  linarith

/-- Cardinality upper bound for `inducedEdges (Box d r)`. -/
lemma card_inducedEdges_Box_le (d r : ℕ) :
    (inducedEdges (Box d r)).card ≤ d * (2 * r + 1) ^ d := by
  unfold inducedEdges
  calc ((Box d r ×ˢ (Finset.univ : Finset (Fin d))).filter _).card
      ≤ (Box d r ×ˢ (Finset.univ : Finset (Fin d))).card := Finset.card_filter_le _ _
    _ = (Box d r).card * d := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ = d * (2 * r + 1) ^ d := by rw [card_Box, mul_comm]

/-! ### 2. Uniform Local Sandwich Comparison via `Δ_S` -/

/-- Any edge `e ∈ inducedEdges (Box d r)` lies at distance `≤ r` from `0`, so
`translateRegion e.1 (Box d S) ⊆ Box d (r + S)`. -/
lemma edge_translate_box_subset {d r S : ℕ} {e : LatticeEdge d} (he : e ∈ inducedEdges (Box d r)) :
    translateRegion e.1 (Box d S) ⊆ Box d (r + S) := by
  intro x hx
  rw [mem_translateRegion_iff, mem_Box_iff] at hx
  have he1 := mem_Box_iff.mp (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  rw [mem_Box_iff]; intro j
  have h1 := he1 j; have h2 := hx j; simp only [Pi.sub_apply] at h2
  exact ⟨by omega, by omega⟩

/-- **Single-edge expectation comparison** on `e ∈ inducedEdges (Box d r)` inside any domain
`Λ ⊇ Box d (r + S)` (`S ≥ 1`) with boundary condition `ξ` not touching `int(Box d (r + S))`:
`E^0_{B_{r+S}}[ω_e] ≤ E^ξ_Λ[ω_e] ≤ E^1_{B_{r+S}}[ω_e]`, and their difference is `≤ disc hd S p q`. -/
lemma fk_box_edge_sandwich {d r S : ℕ} (hd : 0 < d) (hS : 1 ≤ S)
    {Λ : Finset (Site d)} (hsub : Box d (r + S) ⊆ Λ)
    (ξ : Setoid {x : Site d // x ∈ Λ})
    (hξ_out : ∀ u v : {x : Site d // x ∈ Λ}, ξ.r u v → u = v ∨ (u.1 ∉ Box d (r + S) ∧ v.1 ∉ Box d (r + S)) ∨
      (u.1 ∈ innerBoundary (Box d (r + S)) ∧ v.1 ∈ innerBoundary (Box d (r + S))) ∨
      (u.1 ∈ innerBoundary (Box d (r + S)) ∧ v.1 ∉ Box d (r + S)) ∨
      (u.1 ∉ Box d (r + S) ∧ v.1 ∈ innerBoundary (Box d (r + S))))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (e : LatticeEdge d) (he : e ∈ inducedEdges (Box d r)) :
    let heB : e ∈ inducedEdges (Box d (r + S)) := by
      rcases Finset.mem_filter.mp he with ⟨hp', hd'⟩
      rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (by omega) h1, h2⟩,
        Box_subset_Box_lat (by omega) hd'⟩
    let heL : e ∈ inducedEdges Λ := by
      rcases Finset.mem_filter.mp heB with ⟨hp', hd'⟩
      rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd'⟩
    (regionGraph (Box d (r + S))).fkExpect freePartition p q (fun ω => if ω ⟨e, heB⟩ = true then 1 else 0) ≤
      (regionGraph Λ).fkExpect ξ p q (fun ω => if ω ⟨e, heL⟩ = true then 1 else 0) ∧
    (regionGraph Λ).fkExpect ξ p q (fun ω => if ω ⟨e, heL⟩ = true then 1 else 0) ≤
      (regionGraph (Box d (r + S))).fkExpect (wiredPartition (Box d (r + S))) p q (fun ω => if ω ⟨e, heB⟩ = true then 1 else 0) ∧
    (regionGraph (Box d (r + S))).fkExpect (wiredPartition (Box d (r + S))) p q (fun ω => if ω ⟨e, heB⟩ = true then 1 else 0) -
      (regionGraph (Box d (r + S))).fkExpect freePartition p q (fun ω => if ω ⟨e, heB⟩ = true then 1 else 0) ≤
      disc hd S p q := by
  intro heB heL
  let ind (ω : Config {e' : LatticeEdge d // e' ∈ inducedEdges (Box d (r + S))}) : ℝ :=
    if ω ⟨e, heB⟩ = true then 1 else 0
  have hind_inc : IsIncreasing ind := fun ω₁ ω₂ hle => by
    dsimp only [ind]; cases h1 : ω₁ ⟨e, heB⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
    · have := hle ⟨e, heB⟩ h1; simp [this]
  have hlo := region_free_le_region_expect hsub ξ hp0 hp1 hq ind hind_inc
  have hhi := region_le_wired_expect hsub ξ hξ_out hp0 hp1 hq ind hind_inc
  -- Shrink `B_{r+S}` to `e.1 + B_S` for the discrepancy bound!
  let Be := translateRegion e.1 (Box d S)
  have hBe_sub : Be ⊆ Box d (r + S) := edge_translate_box_subset he
  have h0_mem : (0 : Site d) ∈ Box d S := zero_mem_Box d S
  have he0_mem : e ∈ inducedEdges Be := by
    have he1 : e.1 ∈ Be := mem_translateRegion_iff.mpr (by simpa using h0_mem)
    have hst : stepPos e.1 e.2 - e.1 = Function.update (0 : Site d) e.2 1 := by
      funext j; dsimp only [stepPos]; by_cases hj : j = e.2 <;> simp [hj]
    have hd_mem : stepPos e.1 e.2 ∈ Be := mem_translateRegion_iff.mpr (by
      rw [hst, mem_Box_iff]; intro j; by_cases hj : j = e.2
      · subst hj; simp; omega
      · simp [hj])
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he1, Finset.mem_univ _⟩, hd_mem⟩
  let indE (ω : Config {e' : LatticeEdge d // e' ∈ inducedEdges Be}) : ℝ :=
    if ω ⟨e, he0_mem⟩ = true then 1 else 0
  have hindE_inc : IsIncreasing indE := fun ω₁ ω₂ hle => by
    dsimp only [indE]; cases h1 : ω₁ ⟨e, he0_mem⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
    · have := hle ⟨e, he0_mem⟩ h1; simp [this]
  have hfree_ge : (regionGraph Be).fkExpect freePartition p q indE ≤
      (regionGraph (Box d (r + S))).fkExpect freePartition p q ind :=
    region_free_le_region_expect hBe_sub freePartition hp0 hp1 hq indE hindE_inc
  have hwired_le : (regionGraph (Box d (r + S))).fkExpect (wiredPartition (Box d (r + S))) p q ind ≤
      (regionGraph Be).fkExpect (wiredPartition Be) p q indE := by
    refine region_le_wired_expect hBe_sub (wiredPartition (Box d (r + S))) (fun u v huv => ?_) hp0 hp1 hq indE hindE_inc
    rcases huv with rfl | ⟨hu, hv⟩
    · exact Or.inl rfl
    · have hout : ∀ z : Site d, z ∈ innerBoundary (Box d (r + S)) → z ∉ Be ∨ z ∈ innerBoundary Be := by
        intro z hz; by_cases hm : z ∈ Be
        · right; rw [mem_innerBoundary_Box_iff] at hz
          rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff]
          obtain ⟨_, j, hpos | hneg⟩ := hz
          · have he1 := mem_Box_iff.mp (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1 j
            have hzm := mem_Box_iff.mp (mem_translateRegion_iff.mp hm) j
            simp only [Pi.sub_apply] at hzm ⊢
            exact ⟨mem_translateRegion_iff.mp hm, j, Or.inl (by omega)⟩
          · have he1 := mem_Box_iff.mp (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1 j
            have hzm := mem_Box_iff.mp (mem_translateRegion_iff.mp hm) j
            simp only [Pi.sub_apply] at hzm ⊢
            exact ⟨mem_translateRegion_iff.mp hm, j, Or.inr (by omega)⟩
        · exact Or.inl hm
      rcases hout u.1 hu with h1 | h1 <;> rcases hout v.1 hv with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  -- Translate `Be` back to `Box d S`!
  have htr_w : (regionGraph Be).fkExpect (wiredPartition Be) p q indE =
      (regionGraph (Box d S)).fkExpect (wiredPartition (Box d S)) p q
        (fun ω => if ω ⟨(0, e.2), by
          have hst : stepPos (0 : Site d) e.2 = Function.update (0 : Site d) e.2 1 := by
            funext j; dsimp only [stepPos]; by_cases hj : j = e.2 <;> simp [hj]
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h0_mem, Finset.mem_univ _⟩,
            by rw [hst, mem_Box_iff]; intro j; by_cases hj : j = e.2
               · subst hj; simp; omega
               · simp [hj]⟩⟩ = true then 1 else 0) := by
    have h := (regionTranslateIso e.1 (Box d S) true).fkExpect_eq p q indE
    simp only [↓reduceIte] at h
    rw [h]; refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1; dsimp only [indE, FinGraphIso.pushCfg, regionTranslateIso]
    exact congrArg (fun b : Bool => if b = true then (1 : ℝ) else 0)
      (congrArg ω (Subtype.ext (Prod.ext (by change e.1 - e.1 = 0; simp) rfl)))
  have htr_f : (regionGraph Be).fkExpect freePartition p q indE =
      (regionGraph (Box d S)).fkExpect freePartition p q
        (fun ω => if ω ⟨(0, e.2), by
          have hst : stepPos (0 : Site d) e.2 = Function.update (0 : Site d) e.2 1 := by
            funext j; dsimp only [stepPos]; by_cases hj : j = e.2 <;> simp [hj]
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h0_mem, Finset.mem_univ _⟩,
            by rw [hst, mem_Box_iff]; intro j; by_cases hj : j = e.2
               · subst hj; simp; omega
               · simp [hj]⟩⟩ = true then 1 else 0) := by
    have h := (regionTranslateIso e.1 (Box d S) false).fkExpect_eq p q indE
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [h]; refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1; dsimp only [indE, FinGraphIso.pushCfg, regionTranslateIso]
    exact congrArg (fun b : Bool => if b = true then (1 : ℝ) else 0)
      (congrArg ω (Subtype.ext (Prod.ext (by change e.1 - e.1 = 0; simp) rfl)))
  have hdisc : (regionGraph Be).fkExpect (wiredPartition Be) p q indE -
      (regionGraph Be).fkExpect freePartition p q indE ≤ disc hd S p q := by
    rw [htr_w, htr_f]
    have hle := Finset.le_sup' (f := centralDisc hd S p q) (Finset.mem_univ e.2)
    unfold disc; refine le_trans ?_ hle
    unfold centralDisc; rw [dif_pos hS]
  exact ⟨hlo, hhi, by linarith⟩

/-- **Uniform box comparison for any increasing event** supported on `inducedEdges (Box d r)`:
`|φ^ξ_Λ(A) - φ^1_{B_{r+S}}(A)| ≤ |E(B_r)| * disc hd S p q` and
`φ^1_{B_{r+S}}(A) - φ^0_{B_{r+S}}(A) ≤ |E(B_r)| * disc hd S p q`. -/
theorem fk_box_sandwich_event_diff {d r S : ℕ} (hd : 0 < d) (hS : 1 ≤ S)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (A : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d r)} → Prop) :
    let resB (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d (r + S))}) :
        Config {e : LatticeEdge d // e ∈ inducedEdges (Box d r)} :=
      fun e => ω ⟨e.1, by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (by omega) h1, h2⟩,
          Box_subset_Box_lat (by omega) hd'⟩⟩
    (regionGraph (Box d (r + S))).fkEventProb (wiredPartition (Box d (r + S))) p q (fun ω => A (resB ω)) -
      (regionGraph (Box d (r + S))).fkEventProb freePartition p q (fun ω => A (resB ω)) ≤
      ((inducedEdges (Box d r)).card : ℝ) * disc hd S p q := by
  classical
  intro resB
  let E_r : Finset {e : LatticeEdge d // e ∈ inducedEdges (Box d (r + S))} :=
    Finset.univ.filter fun e => e.1 ∈ inducedEdges (Box d r)
  let f : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d (r + S))} → ℝ :=
    fun ω => if A (resB ω) then 1 else 0
  have hLip : ∀ ω₁ ω₂, ω₁ ≤ ω₂ →
      f ω₂ - f ω₁ ≤ 1 * ((E_r.filter (fun e => ω₁ e ≠ ω₂ e)).card : ℝ) := by
    intro ω₁ ω₂ _
    by_cases hsame : ∀ e ∈ E_r, ω₁ e = ω₂ e
    · have hres : resB ω₁ = resB ω₂ := funext fun e =>
        hsame _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
      dsimp only [f]; rw [hres, sub_self]; positivity
    · push_neg at hsame; obtain ⟨e, he, hne⟩ := hsame
      have hpos : (1 : ℝ) ≤ ((E_r.filter (fun e => ω₁ e ≠ ω₂ e)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hne⟩⟩
      dsimp only [f]; split_ifs <;> linarith
  have hlip := fk_coupling_lipschitz (regionGraph (Box d (r + S)))
    (bot_le : freePartition ≤ wiredPartition (Box d (r + S))) hp0 le_rfl hp1 hq E_r f hLip
  have heq_p : ∀ ζ, (regionGraph (Box d (r + S))).fkEventProb ζ p q (fun ω => A (resB ω)) =
      (regionGraph (Box d (r + S))).fkExpect ζ p q f := fun ζ => by
    unfold fkEventProb fkExpect; refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [f]; by_cases h : A (resB ω)
    · rw [show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from if_pos h, if_pos h, mul_one]
    · rw [show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from if_neg h, if_neg h, mul_zero]
  rw [heq_p, heq_p]
  refine hlip.trans ?_; rw [one_mul]
  have hcard_Er : E_r.card = (inducedEdges (Box d r)).card := by
    refine Finset.card_bij (fun e _ => e.1) (fun e he => (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, by
        rcases Finset.mem_filter.mp he with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (by omega) h1, h2⟩,
          Box_subset_Box_lat (by omega) hd'⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
  calc ∑ e ∈ E_r, ((regionGraph (Box d (r + S))).fkExpect (wiredPartition (Box d (r + S))) p q
          (fun ω => if ω e = true then 1 else 0) -
          (regionGraph (Box d (r + S))).fkExpect freePartition p q
          (fun ω => if ω e = true then 1 else 0))
      ≤ ∑ _e ∈ E_r, disc hd S p q := Finset.sum_le_sum fun e he => by
        have h := fk_box_edge_sandwich hd hS (Finset.Subset.refl _) freePartition (fun _ _ h => by
          change _ = _ at h; exact Or.inl h) hp0 hp1 hq e.1 (Finset.mem_filter.mp he).2
        exact h.2.2
    _ = (E_r.card : ℝ) * disc hd S p q := by simp
    _ = ((inducedEdges (Box d r)).card : ℝ) * disc hd S p q := by rw [hcard_Er]

/-- Same sandwich comparison for a free box `B_{r+S}` vs wired `B_{r+S}` on any **decreasing** event:
`φ^0_{B_{r+S}}(A) - φ^1_{B_{r+S}}(A) ≤ |E(B_r)| * disc hd S p q`. -/
theorem fk_box_sandwich_dec_diff {d r S : ℕ} (hd : 0 < d) (hS : 1 ≤ S)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (A : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d r)} → Prop) :
    let resB (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d (r + S))}) :
        Config {e : LatticeEdge d // e ∈ inducedEdges (Box d r)} :=
      fun e => ω ⟨e.1, by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (by omega) h1, h2⟩,
          Box_subset_Box_lat (by omega) hd'⟩⟩
    (regionGraph (Box d (r + S))).fkEventProb freePartition p q (fun ω => A (resB ω)) -
      (regionGraph (Box d (r + S))).fkEventProb (wiredPartition (Box d (r + S))) p q (fun ω => A (resB ω)) ≤
      ((inducedEdges (Box d r)).card : ℝ) * disc hd S p q := by
  intro resB
  have h := fk_box_sandwich_event_diff hd hS hp0 hp1 hq (fun ω => ¬ A ω)
  have hcompl : ∀ ζ, (regionGraph (Box d (r + S))).fkEventProb ζ p q (fun ω => ¬ A (resB ω)) =
      1 - (regionGraph (Box d (r + S))).fkEventProb ζ p q (fun ω => A (resB ω)) := fun ζ => by
    have hs := (regionGraph (Box d (r + S))).sum_fkProb_eq_one ζ hp0.le hp1.le (lt_of_lt_of_le one_pos hq)
    unfold fkEventProb
    have : ∑ ω, @ite ℝ (¬ A (resB ω)) (Classical.propDecidable _) ((regionGraph (Box d (r + S))).fkProb ζ p q ω) 0 +
        ∑ ω, @ite ℝ (A (resB ω)) (Classical.propDecidable _) ((regionGraph (Box d (r + S))).fkProb ζ p q ω) 0 = 1 := by
      rw [← Finset.sum_add_distrib, ← hs]
      refine Finset.sum_congr rfl fun ω _ => by
        by_cases ha : A (resB ω) <;> simp [ha]
    linarith
  have h1 := hcompl (wiredPartition (Box d (r + S)))
  have h2 := hcompl freePartition
  dsimp only [resB] at h1 h2 h ⊢; linarith

/-! ### 3. Free-Box Connection Lower Bound (§2, paragraph 1) -/

/-- Monotonicity of `connRel` in the configuration `ω`. -/
lemma connRel_mono_cfg {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) {ω₁ ω₂ : Config E} (hle : ω₁ ≤ ω₂) {a b : V}
    (h : G.connRel ξ ω₁ a b) : G.connRel ξ ω₂ a b := by
  induction h with
  | rel u v huv => exact Relation.EqvGen.rel u v (huv.elim Or.inl fun ⟨e, he, hend⟩ => Or.inr ⟨e, hle e he, hend⟩)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Finite-energy lower bound for a single edge being open under any finite FK law. -/
lemma fk_single_edge_open_ge {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (e : E) :
    p / (p + q * (1 - p)) ≤ G.fkEventProb ξ p q (fun ω => ω e = true) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- Direct weight comparison for flipping `e` from `false` to `true`:
  have hwt_ratio : ∀ ω : Config E, ω e = false →
      p / (q * (1 - p)) * G.fkWeight ξ p q ω ≤ G.fkWeight ξ p q (Function.update ω e true) := by
    intro ω he
    have hcomp_ge : G.compCount ξ ω ≤ G.compCount ξ (Function.update ω e true) + 1 := by
      -- Opening one edge reduces components by at most 1.
      have h1 : ∀ a b, G.connRel ξ (Function.update ω e true) a b →
          G.connRel ξ ω a b ∨
          (G.connRel ξ ω a (G.src e) ∧ G.connRel ξ ω (G.dst e) b) ∨
          (G.connRel ξ ω a (G.dst e) ∧ G.connRel ξ ω (G.src e) b) := by
        intro a b h; induction h with
        | rel u v huv =>
          rcases huv with hξ | ⟨e', he', hend⟩
          · exact Or.inl (Relation.EqvGen.rel u v (Or.inl hξ))
          · by_cases heq : e' = e
            · subst heq; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
              · exact Or.inr (Or.inr ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
            · rw [Function.update_of_ne heq] at he'
              exact Or.inl (Relation.EqvGen.rel u v (Or.inr ⟨e', he', hend⟩))
        | refl _ => exact Or.inl (Relation.EqvGen.refl _)
        | symm _ _ _ ih =>
          rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (Relation.EqvGen.symm _ _ h)
          · exact Or.inr (Or.inr ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
          · exact Or.inr (Or.inl ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
        | trans _ _ _ _ _ ih1 ih2 =>
          rcases ih1 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih2 with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h3)
          · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h1 h3, h4⟩)
          · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h1 h3, h4⟩)
          · exact Or.inr (Or.inl ⟨h1, Relation.EqvGen.trans _ _ _ h2 h3⟩)
          · exact Or.inr (Or.inl ⟨h1, h4⟩)
          · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h4)
          · exact Or.inr (Or.inr ⟨h1, Relation.EqvGen.trans _ _ _ h2 h3⟩)
          · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h4)
          · exact Or.inr (Or.inr ⟨h1, h4⟩)
      let cs := G.connSetoid ξ ω
      let ct := G.connSetoid ξ (Function.update ω e true)
      let d0 : Quotient cs := Quotient.mk cs (G.dst e)
      have hle_ω : ω ≤ Function.update ω e true := fun e' he' => by
        by_cases hc : e' = e
        · subst hc; exact Function.update_self e' true ω
        · rw [Function.update_of_ne hc]; exact he'
      let proj : Quotient cs → Quotient ct :=
        Quotient.lift (fun v => Quotient.mk ct v)
          (fun a b h => Quotient.sound (connRel_mono_cfg G ξ hle_ω h))
      have hcard_le : Fintype.card (Quotient cs) ≤ Fintype.card (Quotient ct ⊕ Unit) := by
        refine Fintype.card_le_of_injective
          (fun qv => if qv = d0 then Sum.inr () else Sum.inl (proj qv))
          (fun a b hab => by
            by_cases ha : a = d0 <;> by_cases hb : b = d0
            · exact ha.trans hb.symm
            · simp [ha, hb] at hab
            · simp [ha, hb] at hab
            · simp only [ha, hb, ↓reduceIte, Sum.inl.injEq] at hab
              have hq_ind : ∀ (u v : V), Quotient.mk cs u ≠ d0 → Quotient.mk cs v ≠ d0 →
                  proj (Quotient.mk cs u) = proj (Quotient.mk cs v) →
                  Quotient.mk cs u = Quotient.mk cs v := by
                intro u v hu hv huv
                have hr : G.connRel ξ (Function.update ω e true) u v := Quotient.exact huv
                rcases h1 u v hr with h | ⟨_, h2⟩ | ⟨h1', _⟩
                · exact Quotient.sound h
                · exact (hv (Quotient.sound (Relation.EqvGen.symm _ _ h2))).elim
                · exact (hu (Quotient.sound h1')).elim
              exact Quotient.inductionOn₂ a b (fun u v ha hb hab => hq_ind u v ha hb hab) ha hb hab)
      simpa [compCount, Fintype.card_sum] using hcard_le
    have ho : openCount (Function.update ω e true) = openCount ω + 1 := by
      unfold openCount
      have hnot : e ∉ Finset.univ.filter (fun e' => ω e' = true) := by simp [he]
      have : Finset.univ.filter (fun e' => Function.update ω e true e' = true) =
          insert e (Finset.univ.filter (fun e' => ω e' = true)) := by
        ext e'; by_cases h : e' = e <;> simp [h]
      rw [this, Finset.card_insert_of_notMem hnot]
    have hc : closedCount ω = closedCount (Function.update ω e true) + 1 := by
      have h1 := openCount_add_closedCount ω
      have h2 := openCount_add_closedCount (Function.update ω e true)
      omega
    have hqp : q ^ G.compCount ξ ω ≤ q * q ^ G.compCount ξ (Function.update ω e true) := by
      calc q ^ G.compCount ξ ω ≤ q ^ (G.compCount ξ (Function.update ω e true) + 1) :=
            pow_le_pow_right₀ hq hcomp_ge
        _ = q * q ^ G.compCount ξ (Function.update ω e true) := by rw [pow_succ']
    unfold fkWeight
    rw [ho, hc, pow_succ, pow_succ]
    have hden_pos : 0 < q * (1 - p) := mul_pos hq0 (sub_pos.mpr hp1)
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    have hbase : 0 ≤ p ^ openCount ω * (1 - p) ^ closedCount (Function.update ω e true) := by positivity
    calc p * (p ^ openCount ω * ((1 - p) ^ closedCount (Function.update ω e true) * (1 - p)) * q ^ G.compCount ξ ω)
        = (p ^ openCount ω * (1 - p) ^ closedCount (Function.update ω e true) * p * (1 - p)) * q ^ G.compCount ξ ω := by ring
      _ ≤ (p ^ openCount ω * (1 - p) ^ closedCount (Function.update ω e true) * p * (1 - p)) *
            (q * q ^ G.compCount ξ (Function.update ω e true)) :=
          mul_le_mul_of_nonneg_left hqp (by positivity)
      _ = p ^ openCount ω * p * (1 - p) ^ closedCount (Function.update ω e true) *
            q ^ G.compCount ξ (Function.update ω e true) * (q * (1 - p)) := by ring
  have hZ_pos : 0 < G.fkZ ξ p q := G.fkZ_pos ξ hp0 hp1 hq0
  have hsum_F_le : p / (q * (1 - p)) * G.fkEventProb ξ p q (fun ω => ω e = false) ≤
      G.fkEventProb ξ p q (fun ω => ω e = true) := by
    unfold fkEventProb fkProb
    rw [Finset.mul_sum]
    have hL : (∑ ω, p / (q * (1 - p)) * @ite ℝ (ω e = false) (Classical.propDecidable _) (G.fkWeight ξ p q ω / G.fkZ ξ p q) 0) =
        ∑ ω ∈ Finset.univ.filter (fun ω : Config E => ω e = false),
          p / (q * (1 - p)) * (G.fkWeight ξ p q ω / G.fkZ ξ p q) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ω _ => by
        by_cases h : ω e = false
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h, mul_zero]
    have hR : (∑ ω, @ite ℝ (ω e = true) (Classical.propDecidable _) (G.fkWeight ξ p q ω / G.fkZ ξ p q) 0) =
        ∑ ω ∈ Finset.univ.filter (fun ω : Config E => ω e = false),
          G.fkWeight ξ p q (Function.update ω e true) / G.fkZ ξ p q := by
      have h1 : (∑ ω, @ite ℝ (ω e = true) (Classical.propDecidable _) (G.fkWeight ξ p q ω / G.fkZ ξ p q) 0) =
          ∑ ω ∈ Finset.univ.filter (fun ω : Config E => ω e = true),
            G.fkWeight ξ p q ω / G.fkZ ξ p q := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ω _ => by
          by_cases h : ω e = true
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h]
      rw [h1]; symm
      refine Finset.sum_bij (fun ω _ => Function.update ω e true)
        (fun ω _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (fun ω₁ h₁ ω₂ h₂ heq => by
          funext e'; by_cases h : e' = e
          · subst h; rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
          · simpa [Function.update_of_ne h] using congrFun heq e')
        (fun ω hω => ⟨Function.update ω e false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
          by funext e'; by_cases h : e' = e <;> [simp [h, (Finset.mem_filter.mp hω).2]; simp [h]]⟩)
        (fun _ _ => rfl)
    rw [hL, hR]
    exact Finset.sum_le_sum fun ω hω => by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (hwt_ratio ω (Finset.mem_filter.mp hω).2) hZ_pos.le
  have hsum1 : G.fkEventProb ξ p q (fun ω => ω e = false) + G.fkEventProb ξ p q (fun ω => ω e = true) = 1 := by
    have hs := G.sum_fkProb_eq_one ξ hp0.le hp1.le hq0
    unfold fkEventProb; rw [← Finset.sum_add_distrib, ← hs]
    refine Finset.sum_congr rfl fun ω _ => by cases h : ω e <;> simp [h]
  have hden_pos : 0 < q * (1 - p) := mul_pos hq0 (sub_pos.mpr hp1)
  have hden2 : 0 < p + q * (1 - p) := by linarith
  rw [div_le_iff₀ hden2]
  have hmul : p * G.fkEventProb ξ p q (fun ω => ω e = false) ≤
      G.fkEventProb ξ p q (fun ω => ω e = true) * (q * (1 - p)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos] at hsum_F_le
    exact hsum_F_le
  nlinarith

end FkSlab
