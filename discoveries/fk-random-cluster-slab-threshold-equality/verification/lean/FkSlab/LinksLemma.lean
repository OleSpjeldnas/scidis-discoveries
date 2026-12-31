import FkSlab.LinksEnd

/-!
# §3 Lemma `links` (*Joins*)

This module completes the full unconditional, zero-`sorry` proof of Lemma `links` (§3 of `proof.tex`):
1. `stationChain_join`: deterministic chaining of `endpoint_join`, `bigStep_join`, and
   `residualStep_join` along consecutive pairs of `stationChain`.
2. `exists_log4_le_rpow`: elementary asymptotic bound `C * (log T)^4 ≤ T^e`.
3. `lemma_links`: given `d ≥ 1`, `q ≥ 1`, `pc d q < p_m < p_0 < p_+ < 1`, there exist
   `p' ∈ (p_0, p_+)`, `a, b, b_err, h, c_link > 0` (`b < 1/10`, `h < 1/(4*d)`), and `T₀ ≥ 16`
   such that for all `T ≥ T₀`, setting `r = rScale d a (θ(p_m)/4) p_0 q T`, `M = ⌊T^h⌋`,
   for any `x, y : Site d` with `∀ j, (y j - x j).natAbs ≤ r * T^b`, and any `Λ_in ⊆ Λ`
   containing `z + B_{40T}` for every `z` with `inBBox x y z`:
   - (1) `c_link ≤ φ^0_{Λ, p_+, q}(x ↔ y in Λ_in)` (in fact already at `p'`),
   - (2) For any `ξ` on `Λ` disjoint from every `z + B_{2T}` (`inBBox x y z`),
         `φ^ξ_{Λ, p', q}(hasArmAt x x M ∧ hasArmAt y y M ∧ ¬(x ↔ y in Λ_in)) ≤ T^(-b_err)`.
-/

namespace FkSlab

open FinGraph

/-! ### 1. Deterministic chaining along `stationChain` -/

/-- List of consecutive pairs `(a, b)` in a list. -/
def adjPairsList {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: adjPairsList (b :: t)

lemma adjPairsList_length_le {α : Type*} (l : List α) : (adjPairsList l).length ≤ l.length := by
  induction l with
  | nil => simp [adjPairsList]
  | cons a t ih =>
    cases t with
    | nil => simp [adjPairsList]
    | cons b t' => simp [adjPairsList]; omega

/-- Union bound over a list of bad events. -/
lemma fkEventProb_list_union_le' {V E α : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q)
    (l : List α) (B : α → Config E → Prop) :
    G.fkEventProb ξ p q (fun ω => ∃ a ∈ l, B a ω) ≤
    (l.map fun a => G.fkEventProb ξ p q (B a)).sum := by
  classical
  induction l with
  | nil =>
    simp only [List.not_mem_nil, false_and, exists_false, List.map_nil, List.sum_nil]
    unfold fkEventProb; simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsub : G.fkEventProb ξ p q (fun ω => ∃ a ∈ hd :: tl, B a ω) ≤
        G.fkEventProb ξ p q (B hd) + G.fkEventProb ξ p q (fun ω => ∃ a ∈ tl, B a ω) := by
      unfold fkEventProb; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hnn := G.fkProb_nonneg ξ hp0 hp1 hq0 ω
      by_cases h1 : B hd ω <;> by_cases h2 : ∃ a ∈ tl, B a ω
      · have : ∃ a ∈ hd :: tl, B a ω := ⟨hd, List.mem_cons_self, h1⟩
        rw [ite_eq_left this, ite_eq_left h1, ite_eq_left h2]; linarith
      · have : ∃ a ∈ hd :: tl, B a ω := ⟨hd, List.mem_cons_self, h1⟩
        rw [ite_eq_left this, ite_eq_left h1, ite_eq_right h2, add_zero]
      · have : ∃ a ∈ hd :: tl, B a ω := by
          obtain ⟨a, ha, hba⟩ := h2; exact ⟨a, List.mem_cons_of_mem _ ha, hba⟩
        rw [ite_eq_left this, ite_eq_right h1, ite_eq_left h2, zero_add]
      · have : ¬ ∃ a ∈ hd :: tl, B a ω := by
          rintro ⟨a, ha, hba⟩; rcases List.mem_cons.mp ha with rfl | ht
          · exact h1 hba
          · exact h2 ⟨a, ht, hba⟩
        rw [ite_eq_right this, ite_eq_right h1, ite_eq_right h2, add_zero]
    linarith [hsub, ih]

/-- Consecutive pairs commute with `List.map`. -/
private lemma adjPairsList_map {α β : Type*} (f : α → β) (l : List α) :
    (adjPairsList l).map (fun p => (f p.1, f p.2)) = adjPairsList (l.map f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' => simp [adjPairsList, ih]

/-- Consecutive pairs of a list `l` lifted to `l.attach`. -/
private lemma adjPairsList_attach_map {α : Type*} (l : List α) :
    (adjPairsList l.attach).map (fun p => (p.1.1, p.2.1)) = adjPairsList l := by
  have h := adjPairsList_map (Subtype.val : {x // x ∈ l} → α) l.attach
  rwa [List.attach_map_subtype_val] at h

/-- If `x, y` have `M`-arms, every station in `ch` has a `2m`-to-`M` arm, avoids
`eventU z (2m) M₀` and `eventU z (thresh + 2m) (M / 2)`, and every big consecutive pair in
`adjPairs ch` satisfies `ballConnAt z₁ z₂ (2m) (7T)`, then `x ↔ y` inside `Λ_in`. -/
lemma stationChain_join {d s_max thresh m M₀ M T : ℕ} {L : ℕ → ℕ}
    {x y : Site d} {Λ_in : Finset (Site d)}
    {ch : List (Site d)}
    (hh : ch.head? = some x) (hl : ch.getLast? = some y)
    (hch : ch.IsChain (isStationStep s_max thresh L))
    (h2m_M₀ : 2 * m ≤ M₀) (hM₀_M : M₀ ≤ M) (hM_T : M ≤ T)
    (hsmall : thresh + 2 * m ≤ M / 2) (hfit : thresh + M / 2 ≤ M)
    (hL_far : ∀ s, thresh / 4 ≤ s → s ≤ s_max → M₀ + 2 * m + 1 ≤ L s)
    (hL_le : ∀ s, thresh / 4 ≤ s → s ≤ s_max → L s ≤ 2 * T)
    (hbuf : ∀ z ∈ ch, translateRegion z (Box d (10 * T)) ⊆ Λ_in)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ_in})
    (hx_arm : hasArmAt x x M ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
      (hbuf x (List.mem_of_head? hh))) ω)
    (hy_arm : hasArmAt y y M ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
      (hbuf y (List.mem_of_getLast? hl))) ω)
    (hstat_arm : ∀ z (hz : z ∈ ch), hasBallArmAt z (2 * m) M
      ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hbuf z hz)) ω)
    (hstat_nU0 : ∀ z (hz : z ∈ ch), ¬ eventU z (2 * m) M₀
      ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hbuf z hz)) ω)
    (hstat_nUh : ∀ z (hz : z ∈ ch), ¬ eventU z (thresh + 2 * m) (M / 2)
      ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hbuf z hz)) ω)
    (hstep_bc : ∀ p ∈ adjPairsList ch, ∀ (hz₁ : p.1 ∈ ch),
      isStationStep s_max thresh L p.1 p.2 →
      (∃ s, thresh / 4 ≤ s ∧ s ≤ s_max ∧ ∃ j, (p.2 j - p.1 j).natAbs = L s) →
      ballConnAt p.1 p.2 (2 * m) (7 * T)
        ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hbuf p.1 hz₁)) ω) :
    ∃ (hx : x ∈ Λ_in) (hy : y ∈ Λ_in),
      (regionGraph Λ_in).connRel freePartition ω ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hx_mem : x ∈ ch := List.mem_of_head? hh
  have hy_mem : y ∈ ch := List.mem_of_getLast? hl
  have hpick : ∀ z ∈ ch, ∃ u : Site d, u ∈ translateRegion z (Box d (2 * m)) ∧
      ∃ (hz : z ∈ ch), hasArmAt z u M ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hbuf z hz)) ω :=
    fun z hz => by
      obtain ⟨u, hu, ha⟩ := hstat_arm z hz
      exact ⟨u, hu, hz, ha⟩
  choose u hu_2m hu_mem hu_arm using fun (z : {w // w ∈ ch}) => hpick z.1 z.2
  have hchain_u : ∀ (l : List {w // w ∈ ch}) (a b : {w // w ∈ ch}),
      l.head? = some a → l.getLast? = some b →
      l.IsChain (fun p q => isStationStep s_max thresh L p.1 q.1) →
      (∀ p ∈ adjPairsList l, (p.1.1, p.2.1) ∈ adjPairsList ch) →
      ∃ (ha : u a ∈ Λ_in) (hb : u b ∈ Λ_in),
        (regionGraph Λ_in).connRel freePartition ω ⟨u a, ha⟩ ⟨u b, hb⟩ := by
    intro l a b ha_h hb_l hlc hsub_p
    induction l generalizing a with
    | nil => simp at ha_h
    | cons hd tl ih =>
      simp only [List.head?_cons, Option.some.injEq] at ha_h; subst hd
      cases tl with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hb_l; subst hb_l
        have ha_in : u a ∈ Λ_in :=
          ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hbuf a.1 a.2)) (hu_2m a)
        exact ⟨ha_in, ha_in, Relation.EqvGen.refl _⟩
      | cons hd2 tl2 =>
        rw [List.getLast?_cons_cons] at hb_l
        have ⟨hstep, htail⟩ := List.isChain_cons_cons.mp hlc
        have hpair_mem : (a.1, hd2.1) ∈ adjPairsList ch := hsub_p (a, hd2) (by simp [adjPairsList])
        have ⟨hu1, hu2, hcr12⟩ : ∃ (h1 : u a ∈ Λ_in) (h2 : u hd2 ∈ Λ_in),
            (regionGraph Λ_in).connRel freePartition ω ⟨u a, h1⟩ ⟨u hd2, h2⟩ := by
          obtain ⟨j, hsame, hbig | hres⟩ := hstep
          · obtain ⟨s, hs_lo, hs_hi, hlen⟩ := hbig
            have hdist_le : ∀ i : Fin d, (hd2.1 i - a.1 i).natAbs ≤ 2 * T := fun i => by
              by_cases hi : i = j
              · subst hi; rw [hlen]; exact hL_le s hs_lo hs_hi
              · rw [hsame i hi]; simp
            have h1M₀_7T : translateRegion a.1 (Box d M₀) ⊆ translateRegion a.1 (Box d (7 * T)) :=
              translateBox_sub_translateBox (fun _ => by simp; omega)
            have h2M₀_7T : translateRegion hd2.1 (Box d M₀) ⊆ translateRegion a.1 (Box d (7 * T)) :=
              translateBox_sub_translateBox (fun i => by have := hdist_le i; omega)
            exact bigStep_join h2m_M₀ hM₀_M
              ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hbuf a.1 a.2))
              ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hbuf a.1 a.2))
              ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hbuf hd2.1 hd2.2))
              h1M₀_7T h2M₀_7T
              ⟨j, by rw [hlen]; exact hL_far s hs_lo hs_hi⟩
              (hu_2m a) (hu_2m hd2) ω
              (hu_arm a) (hu_arm hd2)
              (hstep_bc (a.1, hd2.1) hpair_mem a.2 ⟨j, hsame, Or.inl ⟨s, hs_lo, hs_hi, hlen⟩⟩
                ⟨s, hs_lo, hs_hi, j, hlen⟩)
              (hstat_nU0 a.1 a.2) (hstat_nU0 hd2.1 hd2.2)
          · have hdist_t : ∀ i : Fin d, (hd2.1 i - a.1 i).natAbs ≤ thresh := fun i => by
              by_cases hi : i = j
              · subst hi; exact hres.2
              · rw [hsame i hi]; simp
            exact residualStep_join hdist_t hsmall hfit
              ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hbuf a.1 a.2))
              ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hbuf hd2.1 hd2.2))
              (hu_2m a) (hu_2m hd2) ω
              (hu_arm a) (hu_arm hd2) (hstat_nUh a.1 a.2)
        obtain ⟨h2', h3, hcr23⟩ := ih hd2 rfl hb_l htail fun p hp => hsub_p p (by simp [adjPairsList, hp])
        exact ⟨hu1, h3, Relation.EqvGen.trans _ _ _ hcr12 hcr23⟩
  let ch' : List {w // w ∈ ch} := ch.attach
  have hmap_ch' : ch'.map Subtype.val = ch := List.attach_map_subtype_val ch
  have hch'_h : ch'.head? = some ⟨x, hx_mem⟩ := by
    have hhd : (ch'.map Subtype.val).head? = some x := by rw [hmap_ch']; exact hh
    rw [List.head?_map] at hhd
    cases h : ch'.head? with
    | none => rw [h] at hhd; simp at hhd
    | some z =>
      rw [h] at hhd; simp only [Option.map_some, Option.some.injEq] at hhd
      exact congrArg some (Subtype.ext hhd)
  have hch'_l : ch'.getLast? = some ⟨y, hy_mem⟩ := by
    have hgl : (ch'.map Subtype.val).getLast? = some y := by rw [hmap_ch']; exact hl
    rw [List.getLast?_map] at hgl
    cases h : ch'.getLast? with
    | none => rw [h] at hgl; simp at hgl
    | some z =>
      rw [h] at hgl; simp only [Option.map_some, Option.some.injEq] at hgl
      exact congrArg some (Subtype.ext hgl)
  have hch'_c : ch'.IsChain (fun p q => isStationStep s_max thresh L p.1 q.1) := by
    have hof : ∀ (l : List {w // w ∈ ch}),
        (l.map Subtype.val).IsChain (isStationStep s_max thresh L) →
        l.IsChain (fun p q => isStationStep s_max thresh L p.1 q.1) := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        cases t with
        | nil => simp
        | cons b t' =>
          intro hm; rw [List.map_cons, List.map_cons] at hm
          exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hm).1, ih (List.isChain_cons_cons.mp hm).2⟩
    exact hof ch' (by rw [hmap_ch']; exact hch)
  have hch'_p : ∀ p ∈ adjPairsList ch', (p.1.1, p.2.1) ∈ adjPairsList ch := fun p hp => by
    rw [← adjPairsList_attach_map ch]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨hux_in, huy_in, hcr_u⟩ := hchain_u ch' ⟨x, hx_mem⟩ ⟨y, hy_mem⟩ hch'_h hch'_l hch'_c hch'_p
  obtain ⟨hx_in, hux_in', hcr_x⟩ := endpoint_join h2m_M₀ hM₀_M
    ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hbuf x hx_mem))
    (hu_2m ⟨x, hx_mem⟩) ω hx_arm (hu_arm ⟨x, hx_mem⟩) (hstat_nU0 x hx_mem)
  obtain ⟨hy_in, huy_in', hcr_y⟩ := endpoint_join h2m_M₀ hM₀_M
    ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hbuf y hy_mem))
    (hu_2m ⟨y, hy_mem⟩) ω hy_arm (hu_arm ⟨y, hy_mem⟩) (hstat_nU0 y hy_mem)
  exact ⟨hx_in, hy_in, Relation.EqvGen.trans _ _ _ hcr_x
    (Relation.EqvGen.trans _ _ _ hcr_u (Relation.EqvGen.symm _ _ hcr_y))⟩

/-! ### 2. Asymptotic helper and main Lemma `links` -/

/-- For any `C > 0` and `e > 0`, `C * (log T)^4 ≤ T^e` for all sufficiently large `T`. -/
lemma exists_log4_le_rpow (C e : ℝ) (hC : 0 < C) (he : 0 < e) :
    ∃ T₀ : ℕ, 16 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T → C * (Real.log (T : ℝ)) ^ 4 ≤ (T : ℝ) ^ e := by
  have hbase : ∃ N : ℕ, 16 ≤ N ∧ ∀ T : ℕ, N ≤ T → max 1 (C * (8 / e) ^ 4) ≤ (T : ℝ) ^ (e / 2) := by
    let M := max 1 (C * (8 / e) ^ 4)
    refine ⟨max 16 (Nat.ceil (M ^ (2 / e)) + 1), le_max_left _ _, fun T hT => ?_⟩
    have hT_ge : M ^ (2 / e) ≤ (T : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (show Nat.ceil (M ^ (2 / e)) ≤ T by have := (le_max_right 16 _).trans hT; omega))
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (lt_of_lt_of_le one_pos (le_max_left _ _)).le _) hT_ge (show 0 ≤ e / 2 by positivity)
    rw [← Real.rpow_mul (lt_of_lt_of_le one_pos (le_max_left _ _)).le,
      show 2 / e * (e / 2) = 1 by field_simp [he.ne'], Real.rpow_one] at hpow
    exact hpow
  obtain ⟨N, hN16, hN⟩ := hbase
  refine ⟨N, hN16, fun T hT => ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega))
  have hlog_le : Real.log (T : ℝ) ≤ (8 / e) * (T : ℝ) ^ (e / 8) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT_pos (e / 8))
    rw [Real.log_rpow hT_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left (show (e / 8) * Real.log (T : ℝ) ≤ (T : ℝ) ^ (e / 8) by linarith)
      (show 0 ≤ 8 / e by positivity)
    have hc : (8 / e) * ((e / 8) * Real.log (T : ℝ)) = Real.log (T : ℝ) := by field_simp [he.ne']
    rw [hc] at h2; exact h2
  have hpow4 : (Real.log (T : ℝ)) ^ 4 ≤ (8 / e) ^ 4 * (T : ℝ) ^ (e / 2) := by
    calc _ ≤ ((8 / e) * (T : ℝ) ^ (e / 8)) ^ 4 := pow_le_pow_left₀ hlog_nn hlog_le 4
      _ = (8 / e) ^ 4 * ((T : ℝ) ^ (e / 8)) ^ (4 : ℕ) := mul_pow _ _ _
      _ = (8 / e) ^ 4 * (T : ℝ) ^ (e / 2) := by
          congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; push_cast; ring
  have hbig : C * (8 / e) ^ 4 ≤ (T : ℝ) ^ (e / 2) := (le_max_right _ _).trans (hN T hT)
  calc C * (Real.log (T : ℝ)) ^ 4
      ≤ C * ((8 / e) ^ 4 * (T : ℝ) ^ (e / 2)) := mul_le_mul_of_nonneg_left hpow4 hC.le
    _ = (C * (8 / e) ^ 4) * (T : ℝ) ^ (e / 2) := by ring
    _ ≤ (T : ℝ) ^ (e / 2) * (T : ℝ) ^ (e / 2) := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = (T : ℝ) ^ e := by rw [← Real.rpow_add hT_pos]; congr 1; ring

/-- Elementary ratio bound for `deficit_axial_step` (extracted to keep `lemma_links` fast). -/
private lemma deficit_rho_close {d s : ℕ} (hd : 0 < d) {c_step Llog target : ℝ}
    (hcstep_pos : 0 < c_step) (hcstep_half : c_step ≤ 1 / 2)
    (hcstep_tgt : c_step ≤ target) (htgt_nn : 0 ≤ target)
    (hLlog_ge1 : 1 ≤ Llog)
    (hsc : (2 : ℝ) ≤ (s : ℝ) * c_step / (2 * Llog)) :
    ((2 * (⌊(s : ℝ) * c_step / (2 * Llog)⌋₊ : ℝ) + 1) ^ d) / ((Box d s).card : ℝ) ≤
    target / Llog := by
  have hLlog_pos : 0 < Llog := lt_of_lt_of_le one_pos hLlog_ge1
  let ρ : ℕ := ⌊(s : ℝ) * c_step / (2 * Llog)⌋₊
  have hρ_le : (ρ : ℝ) ≤ (s : ℝ) * c_step / (2 * Llog) := Nat.floor_le (by positivity)
  have h2eq : 2 * ((s : ℝ) * c_step / (2 * Llog)) = (s : ℝ) * c_step / Llog := by
    field_simp [hLlog_pos.ne']
  have h2ρ : 2 * (ρ : ℝ) ≤ (s : ℝ) * c_step / Llog := by linarith
  have h1 : 1 ≤ (s : ℝ) * c_step / Llog := by linarith
  have h2ρ1 : 2 * (ρ : ℝ) + 1 ≤ (2 * (s : ℝ) + 1) * (c_step / Llog) := by
    calc 2 * (ρ : ℝ) + 1 ≤ (s : ℝ) * c_step / Llog + (s : ℝ) * c_step / Llog := by linarith
      _ = 2 * (s : ℝ) * (c_step / Llog) := by ring
      _ ≤ (2 * (s : ℝ) + 1) * (c_step / Llog) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hcstep_pos.le hLlog_pos.le)
  have hq_le1 : c_step / Llog ≤ 1 := (div_le_one hLlog_pos).mpr (by linarith)
  have hratio_le : (2 * (ρ : ℝ) + 1) / (2 * (s : ℝ) + 1) ≤ c_step / Llog :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [h2ρ1, mul_comm (2 * (s : ℝ) + 1) (c_step / Llog)])
  rw [card_Box]; push_cast; rw [← div_pow]
  calc ((2 * (ρ : ℝ) + 1) / (2 * (s : ℝ) + 1)) ^ d
      ≤ (c_step / Llog) ^ d := pow_le_pow_left₀ (by positivity) hratio_le d
    _ ≤ (c_step / Llog) ^ 1 := pow_le_pow_of_le_one (by positivity) hq_le1 hd
    _ = c_step / Llog := pow_one _
    _ ≤ target / Llog := div_le_div_of_nonneg_right hcstep_tgt hLlog_pos.le

set_option maxHeartbeats 4000000 in
/-- **Lemma `links` (§3 of `proof.tex`)**:
for any `d ≥ 1`, `q ≥ 1`, and `pc d q < p_m < p_0 < p_+ < 1`, there exist `p' ∈ (p_0, p_+)`,
exponents `a, b, b_err, h > 0` with `b < 1/10` and `h < 1/(4*d)`, a constant `c_link > 0`,
and a threshold `T₀ ≥ 16` such that for all `T ≥ T₀`, setting
`r = rScale d a (θ(p_m)/4) p_0 q T` and `M = ⌊T^h⌋`, for any `x, y : Site d` with
`∀ j, (y j - x j).natAbs ≤ r * T^b`, and any `Λ_in ⊆ Λ` containing `z + B_{40T}` for every
`z` with `inBBox x y z`:
1. `c_link ≤ φ^0_{Λ, p_+, q}(x ↔ y in Λ_in)` (in fact already at `p'`),
2. For any `ξ` on `Λ` identifying only vertices strictly outside every `z + B_{2T}` (`inBBox x y z`),
   `φ^ξ_{Λ, p', q}(hasArmAt x x M ∧ hasArmAt y y M ∧ ¬(x ↔ y in Λ_in)) ≤ T^(-b_err)`. -/
theorem lemma_links {d : ℕ} (hd : 0 < d) {q p_m p_0 p_plus : ℝ}
    (hq : 1 ≤ q) (hpc_lt : pc d q < p_m) (hpm0 : p_m < p_0)
    (hp0p : p_0 < p_plus) (hpp1 : p_plus < 1) :
    ∃ (p' a b b_err h c_link : ℝ) (T₀ : ℕ),
      p_0 < p' ∧ p' < p_plus ∧
      0 < a ∧ 0 < b ∧ b < 1 / 10 ∧ 0 < b_err ∧ 0 < h ∧ h < 1 / (4 * (d : ℝ)) ∧
      0 < c_link ∧ 16 ≤ T₀ ∧
      ∀ (T : ℕ), T₀ ≤ T →
        let r : ℕ := rScale d a (theta d p_m q / 4) p_0 q T
        let M : ℕ := ⌊(T : ℝ) ^ h⌋₊
        M ≤ T ∧
        ∀ (x y : Site d),
          (∀ j : Fin d, ((y j - x j).natAbs : ℝ) ≤ (r : ℝ) * (T : ℝ) ^ b) →
          ∀ {Λ_in Λ : Finset (Site d)} (hin : Λ_in ⊆ Λ)
            (hbuf : ∀ z : Site d, inBBox x y z → translateRegion z (Box d (40 * T)) ⊆ Λ_in)
            (hM_le : M ≤ T),
            let hMx : translateRegion x (Box d M) ⊆ Λ :=
              (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf x (inBBox_self_left x y)).trans hin)
            let hMy : translateRegion y (Box d M) ⊆ Λ :=
              (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf y (inBBox_self_right x y)).trans hin)
            let connIn (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
              ∃ (hx : x ∈ Λ_in) (hy : y ∈ Λ_in),
                (regionGraph Λ_in).connRel freePartition (resRegionCfg hin ω) ⟨x, hx⟩ ⟨y, hy⟩
            (c_link ≤ (regionGraph Λ).fkEventProb freePartition p_plus q connIn) ∧
            (∀ (ξ : Setoid {w : Site d // w ∈ Λ}),
              (∀ z : Site d, inBBox x y z →
                ∀ u v : {w : Site d // w ∈ Λ}, ξ.r u v →
                  u = v ∨
                  (u.1 ∉ translateRegion z (Box d (2 * T)) ∧ v.1 ∉ translateRegion z (Box d (2 * T)))) →
              (regionGraph Λ).fkEventProb ξ p' q
                (fun ω => hasArmAt x x M hMx ω ∧ hasArmAt y y M hMy ω ∧ ¬ connIn ω) ≤
              (T : ℝ) ^ (-b_err)) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hpm_pos : 0 < p_m := lt_of_le_of_lt (show 0 ≤ pc d q by
    unfold pc; exact Real.sInf_nonneg fun _ hp => hp.1.1) hpc_lt
  have hp0_pos : 0 < p_0 := lt_trans hpm_pos hpm0
  have hθm_pos : 0 < theta d p_m q := by
    obtain ⟨p_lo, hp_lo_mem, hp_lo_lt⟩ := exists_lt_of_csInf_lt
      (s := {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < theta d p q})
      ⟨1, ⟨zero_le_one, le_rfl⟩, by
        unfold theta; exact lt_of_lt_of_le one_pos (le_csInf ⟨wiredArmProb d 0 1 q, 0, rfl⟩
          fun _ ⟨n, hn⟩ => hn ▸ wiredArmProb_one hd n hq)⟩ hpc_lt
    exact lt_of_lt_of_le hp_lo_mem.2
      (theta_mono_p d hp_lo_mem.1.1 hp_lo_lt.le (hpm0.trans (hp0p.trans hpp1)).le hq)
  -- Concrete positive exponents matching `proof.tex` §3.
  let δ : ℝ := 1 / (12 * (d : ℝ) ^ 2)
  let h : ℝ := 1 / (8 * (d : ℝ))
  let a : ℝ := h * δ / 8
  let g : ℝ := a / 4
  let l : ℝ := g * δ / 8
  let i_e : ℝ := l / 4
  let j_e : ℝ := i_e * δ / 4
  have hδ0 : 0 < δ := by positivity
  have hδ_hi : 3 * (d : ℝ) ^ 2 * δ < 1 / 2 := by
    dsimp only [δ]; have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    field_simp [hd2.ne']; norm_num
  have hh0 : 0 < h := by positivity
  have hh_hi : h < 1 / (4 * (d : ℝ)) := by
    dsimp only [h]; have hd1 : (0 : ℝ) < (d : ℝ) := by positivity
    field_simp [hd1.ne']; norm_num
  have ha0 : 0 < a := by positivity
  have ha_hi : a < h * δ / 4 := by dsimp only [a]; linarith [mul_pos hh0 hδ0]
  have hg0 : 0 < g := by positivity
  have hg_hi : g < a / 2 := by dsimp only [g]; linarith
  have hl0 : 0 < l := by positivity
  have hl_hi : l < g * δ / 4 := by dsimp only [l]; linarith [mul_pos hg0 hδ0]
  have hi0 : 0 < i_e := by positivity
  have hi_hi : i_e < l / 2 := by dsimp only [i_e]; linarith
  have hj0 : 0 < j_e := by positivity
  have hj_hi : j_e < i_e * δ / 2 := by dsimp only [j_e]; linarith [mul_pos hi0 hδ0]
  have hh_lt1 : h < 1 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have : 1 / (4 * (d : ℝ)) ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hδ_lt1 : δ < 1 := by
    dsimp only [δ]; have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast (show 1 ≤ d ^ 2 by nlinarith)
    rw [div_lt_one (by positivity)]; nlinarith
  -- Parameters `p_0 < p_a < p_b < p' < p_+ < 1`.
  let p_a : ℝ := p_0 + (p_plus - p_0) / 4
  let p_b : ℝ := p_0 + (p_plus - p_0) / 2
  have hp0a : p_0 < p_a := by dsimp only [p_a]; linarith
  have hpab : p_a < p_b := by dsimp only [p_a, p_b]; linarith
  have hpbp : p_b < p_plus := by dsimp only [p_b]; linarith
  have hpb1 : p_b < 1 := lt_trans hpbp hpp1
  let u_loc : ℝ := p_0 + 5 * (p_plus - p_0) / 8
  let v_loc : ℝ := p_0 + 7 * (p_plus - p_0) / 8
  have hpbu : p_b < u_loc := by dsimp only [p_b, u_loc]; linarith
  have huv : u_loc < v_loc := by dsimp only [u_loc, v_loc]; linarith
  have hvp : v_loc < p_plus := by dsimp only [v_loc]; linarith
  obtain ⟨p', C₁, C₂, hp'_mem, hC₁_pos, hC₂_pos, hdisc_p', hU_p'⟩ :=
    exists_good_local_param hd hq (lt_trans (lt_trans hpc_lt hpm0) (lt_trans hp0a (lt_trans hpab hpbu)))
      huv (lt_trans hvp hpp1) hδ0 hδ_hi
  have hp0_lt_p' : p_0 < p' := lt_of_lt_of_le (lt_trans (lt_trans hp0a hpab) hpbu) hp'_mem.1
  have hpb_lt_p' : p_b < p' := lt_of_lt_of_le hpbu hp'_mem.1
  have hp'_lt_pp : p' < p_plus := lt_of_le_of_lt hp'_mem.2 hvp
  have hp'_pos : 0 < p' := lt_trans hp0_pos hp0_lt_p'
  have hp'_lt1 : p' < 1 := lt_trans hp'_lt_pp hpp1
  obtain ⟨C_h, c_h, hCh_pos, hch_pos, hhBox⟩ :=
    fk_power_law_h hd hq (lt_trans hpc_lt hpm0) hp0_lt_p' hp'_lt1
  let c_step : ℝ := min (1 / 2) (9 * (p_0 - p_m) * (theta d p_m q / 4) ^ 2 / 2)
  have hcstep_pos : 0 < c_step := lt_min (by norm_num) (by
    have : 0 < p_0 - p_m := by linarith
    positivity)
  let c_init : ℝ := (9 * (p_0 - p_m) * (theta d p_m q / 4) ^ 2 / 2) ^ 2
  have hcinit_pos : 0 < c_init := by
    have : 0 < p_0 - p_m := by linarith
    positivity
  obtain ⟨c₂, T_amp, hc₂_pos, hTamp16, hamp⟩ :=
    fk_box_amplification hd hq (lt_trans (lt_trans hpc_lt hpm0) hp0a) hpab hpb1 hcinit_pos
      hδ0 hδ_hi hh0 hh_hi ha0 ha_hi hg0 hg_hi hl0 hl_hi hi0 hi_hi hj0 hj_hi
  have hdh_lt : (d : ℝ) * h < 1 / 2 := by
    dsimp only [h]; have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
    field_simp [hd0.ne']; norm_num
  let b_raw : ℝ := min (min c₂ (c_h * l)) (min (1 / 2 - (d : ℝ) * h) (min (g / 2) (1 / 4)))
  have hbraw_pos : 0 < b_raw :=
    lt_min (lt_min hc₂_pos (mul_pos hch_pos hl0))
      (lt_min (by linarith) (lt_min (by positivity) (by norm_num)))
  let b : ℝ := min (b_raw / 4) (1 / 20)
  have hb_pos : 0 < b := lt_min (by positivity) (by norm_num)
  have hb_lt10 : b < 1 / 10 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let b_err : ℝ := b_raw / 4
  have hberr_pos : 0 < b_err := by positivity
  let c_link : ℝ := (theta d p_m q) ^ 2 / 8
  have hclink_pos : 0 < c_link := by positivity
  let α_c : ℝ := 4 / c_step
  have hαc_pos : 0 < α_c := by positivity
  have hrpow_big : ∀ e C : ℝ, 0 < e → ∃ N : ℕ, 16 ≤ N ∧ ∀ T : ℕ, N ≤ T → C ≤ (T : ℝ) ^ e :=
    fun e C he => ⟨max 16 (Nat.ceil ((max C 1) ^ (1 / e)) + 1), le_max_left _ _, fun T hT => by
      have h1 : (max C 1) ^ (1 / e) ≤ (T : ℝ) := (Nat.le_ceil _).trans (by
        exact_mod_cast (show Nat.ceil ((max C 1) ^ (1 / e)) ≤ T by have := (le_max_right 16 _).trans hT; omega))
      have h2 := Real.rpow_le_rpow (by positivity) h1 he.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one] at h2
      exact (le_max_left C 1).trans h2⟩
  let C_ev : ℝ := 1 + C_h * (2 : ℝ) ^ c_h + (d : ℝ) * (3 : ℝ) ^ d * C₁ +
    C₂ * (2 : ℝ) ^ (1 / 2 : ℝ) + 2 * (d : ℝ) * (3 : ℝ) ^ d * C₁ +
    C₂ * (2 : ℝ) ^ (1 / 2 : ℝ) * 2 + 2 * (d : ℝ) * (3 : ℝ) ^ d * C₁
  have hCev_pos : 0 < C_ev := by positivity
  let C_st : ℝ := (d : ℝ) * (4 + 4 * α_c + 64 * α_c + 2) + 4
  have hCst_pos : 0 < C_st := by positivity
  obtain ⟨N1, _, hN1⟩ := exists_log4_le_rpow (4 * α_c) a (by positivity) ha0
  obtain ⟨N2, _, hN2⟩ := exists_log4_le_rpow (8 * α_c) (a - g) (by positivity) (by nlinarith)
  obtain ⟨N3, _, hN3⟩ := hrpow_big (g - l) 16 (by nlinarith)
  obtain ⟨N4, _, hN4⟩ := hrpow_big (h - a) 64 (by nlinarith)
  obtain ⟨N5, _, hN5⟩ := hrpow_big (g * δ - l) 8 (by nlinarith)
  obtain ⟨N6, _, hN6⟩ := hrpow_big (h * δ - a) 64 (by nlinarith)
  obtain ⟨N7, _, hN7⟩ := hrpow_big l 4 hl0
  obtain ⟨N8, _, hN8⟩ := hrpow_big g 4 hg0
  obtain ⟨N9, _, hN9⟩ := hrpow_big h 8 hh0
  obtain ⟨N10, _, hN10⟩ := hrpow_big a 16 ha0
  obtain ⟨N11, _, hN11⟩ := hrpow_big (1 / 2 - (d : ℝ) * h) (2 * (d : ℝ) * (3 : ℝ) ^ d * C₁ / theta d p_m q) (by linarith)
  obtain ⟨N12, _, hN12⟩ := exists_log4_le_rpow (2 * C_ev * C_st) (b_raw / 2) (by positivity) (by positivity)
  obtain ⟨N13, _, hN13⟩ := hrpow_big b_err (8 / (theta d p_m q) ^ 2) hberr_pos
  obtain ⟨N14, _, hN14⟩ := hrpow_big (1 - a) 16 (by nlinarith [ha_hi, hh_lt1, hδ_lt1])
  let T₀ : ℕ := max (max (max T_amp N1) (max N2 N3))
    (max (max (max N4 N5) (max N6 N7)) (max (max (max N8 N9) (max N10 N11)) (max (max N12 N13) N14)))
  have hT₀16 : 16 ≤ T₀ := le_trans hTamp16 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨p', a, b, b_err, h, c_link, T₀, hp0_lt_p', hp'_lt_pp, ha0, hb_pos, hb_lt10, hberr_pos,
    hh0, hh_hi, hclink_pos, hT₀16, ?_⟩
  intro T hT
  have ht_amp : T_amp ≤ T := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hT
  have ht1 : N1 ≤ T := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hT
  have ht2 : N2 ≤ T := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hT
  have ht3 : N3 ≤ T := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hT
  have ht4 : N4 ≤ T := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hT
  have ht5 : N5 ≤ T := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hT
  have ht6 : N6 ≤ T := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hT
  have ht7 : N7 ≤ T := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hT
  have ht8 : N8 ≤ T := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hT
  have ht9 : N9 ≤ T := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hT
  have ht10 : N10 ≤ T := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hT
  have ht11 : N11 ≤ T := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hT
  have ht12 : N12 ≤ T := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hT
  have ht13 : N13 ≤ T := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hT
  have ht14 : N14 ≤ T := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hT
  dsimp only
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hT1_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have hlogT_ge1 : 1 ≤ Real.log (T : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (T : ℝ) := Real.log_le_log (Real.exp_pos 1) (by
          have := Real.exp_one_lt_d9
          have : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (hT₀16.trans hT)
          linarith)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  let Llog : ℝ := (Real.log (T : ℝ)) ^ 2 + Real.log 2
  have hLlog_pos : 0 < Llog := by dsimp only [Llog]; positivity
  have hLlog_le : Llog ≤ 2 * (Real.log (T : ℝ)) ^ 2 := by dsimp only [Llog]; nlinarith [hlogT_ge1, hlog2_le]
  let α : ℝ := α_c * Llog
  have hα_ge1 : 1 ≤ α := by
    have : 1 ≤ α_c := by dsimp only [α_c]; rw [one_le_div hcstep_pos]; exact (min_le_left _ _).trans (by norm_num)
    have : 1 ≤ Llog := by dsimp only [Llog]; nlinarith [hlogT_ge1, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    nlinarith
  let r : ℕ := rScale d a (theta d p_m q / 4) p_0 q T
  let m : ℕ := ⌊(T : ℝ) ^ l⌋₊
  let M₀ : ℕ := ⌊(T : ℝ) ^ g⌋₊
  let M : ℕ := ⌊(T : ℝ) ^ h⌋₊
  let a_ceil : ℕ := ⌈(T : ℝ) ^ a⌉₊
  let thresh : ℕ := 8 * a_ceil
  let s_max : ℕ := r - 1
  have hm_ge_half : (T : ℝ) ^ l / 2 ≤ (m : ℝ) := by
    have hfl : (T : ℝ) ^ l - 1 < (m : ℝ) := Nat.sub_one_lt_floor _; linarith [hN7 T ht7]
  have hm1 : 1 ≤ m := Nat.cast_le (α := ℝ).mp (by push_cast; linarith [hN7 T ht7, hm_ge_half])
  have hM₀_ge_half : (T : ℝ) ^ g / 2 ≤ (M₀ : ℝ) := by
    have hfl : (T : ℝ) ^ g - 1 < (M₀ : ℝ) := Nat.sub_one_lt_floor _; linarith [hN8 T ht8]
  have hM₀_pos : 1 ≤ M₀ := Nat.cast_le (α := ℝ).mp (by push_cast; linarith [hN8 T ht8, hM₀_ge_half])
  have hM_ge_half : (T : ℝ) ^ h / 2 ≤ (M : ℝ) := by
    have hfl : (T : ℝ) ^ h - 1 < (M : ℝ) := Nat.sub_one_lt_floor _; linarith [hN9 T ht9]
  have hM_le_T : M ≤ T :=
    Nat.cast_le (α := ℝ).mp ((Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hT1_r hh_lt1.le).trans_eq (Real.rpow_one _)))
  have h2m_M₀ : 2 * m ≤ M₀ := by
    have h1 : (2 * m : ℝ) ≤ (M₀ : ℝ) := by
      have hm_le : (m : ℝ) ≤ (T : ℝ) ^ l := Nat.floor_le (by positivity)
      have hgl : 16 * (T : ℝ) ^ l ≤ (T : ℝ) ^ g :=
        (mul_le_mul_of_nonneg_right (hN3 T ht3) (by positivity)).trans_eq
          (by rw [← Real.rpow_add hT_pos, show g - l + l = g by ring])
      linarith [hM₀_ge_half]
    exact_mod_cast h1
  have hM₀_M : M₀ ≤ M := by
    have h1 : (M₀ : ℝ) ≤ (M : ℝ) := by
      have hg_le : (M₀ : ℝ) ≤ (T : ℝ) ^ g := Nat.floor_le (by positivity)
      have hga : (T : ℝ) ^ g ≤ (T : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_le hT1_r (by nlinarith [hg_hi, ha0])
      have hah : 64 * (T : ℝ) ^ a ≤ (T : ℝ) ^ h :=
        (mul_le_mul_of_nonneg_right (hN4 T ht4) (by positivity)).trans_eq
          (by rw [← Real.rpow_add hT_pos, show h - a + a = h by ring])
      linarith [hM_ge_half]
    exact_mod_cast h1
  have hthresh_small : thresh + 2 * m ≤ M / 2 := by
    have h1 : ((thresh + 2 * m : ℕ) : ℝ) ≤ (M : ℝ) / 2 - 1 := by
      have ha_le : (a_ceil : ℝ) ≤ (T : ℝ) ^ a + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hm_le : (m : ℝ) ≤ (T : ℝ) ^ a := by
        have hl_le_a : l ≤ a := by
          have hgd : g * δ ≤ g := (mul_le_mul_of_nonneg_left hδ_lt1.le hg0.le).trans_eq (mul_one g)
          linarith [hl_hi, hg_hi, hgd, hg0, ha0]
        exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hT1_r hl_le_a)
      have hah : 64 * (T : ℝ) ^ a ≤ (T : ℝ) ^ h :=
        (mul_le_mul_of_nonneg_right (hN4 T ht4) (by positivity)).trans_eq
          (by rw [← Real.rpow_add hT_pos, show h - a + a = h by ring])
      push_cast [thresh]; linarith [hN10 T ht10, hM_ge_half]
    have hdiv : (M : ℝ) / 2 - 1 ≤ ((M / 2 : ℕ) : ℝ) := by
      have := Nat.div_add_mod M 2; have := Nat.mod_lt M (by norm_num : 0 < 2)
      have : (M : ℝ) < 2 * (((M / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast (by omega : M < 2 * (M / 2 + 1))
      linarith
    exact Nat.cast_le (α := ℝ).mp (h1.trans hdiv)
  have hthresh_fit : thresh + M / 2 ≤ M := by
    have hdiv : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
      have : 2 * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by have := Nat.div_mul_le_self M 2; omega : 2 * (M / 2) ≤ M)
      linarith
    have h1 : (thresh : ℝ) ≤ (M : ℝ) / 2 := by
      have : ((thresh + 2 * m : ℕ) : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by exact_mod_cast hthresh_small
      push_cast at this; linarith
    exact Nat.cast_le (α := ℝ).mp (by push_cast; linarith)
  have ha_ceil_le_T4 : 4 * a_ceil ≤ T := by
    have h1 : (4 * a_ceil : ℝ) ≤ (T : ℝ) := by
      have ha_le : (a_ceil : ℝ) ≤ (T : ℝ) ^ a + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hT_big : 8 * (T : ℝ) ^ a ≤ (T : ℝ) := by
        calc 8 * (T : ℝ) ^ a ≤ (T : ℝ) ^ (1 - a) * (T : ℝ) ^ a := by
              have h14 := hN14 T ht14
              exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hT_pos a).le
          _ = (T : ℝ) := by rw [← Real.rpow_add hT_pos, show 1 - a + a = 1 by ring, Real.rpow_one]
      have hN10_T : 16 ≤ (T : ℝ) ^ a := hN10 T ht10
      linarith
    exact_mod_cast h1
  have hr_ge_ceil : a_ceil ≤ r := rScale_ge_ceil d a (theta d p_m q / 4) p_0 q T (by omega)
  have hr_le_half : r ≤ T / 2 + 1 := rScale_le_half_succ d a (theta d p_m q / 4) p_0 q T
  have hsmax_le_half : s_max ≤ T / 2 := by dsimp only [s_max]; omega
  -- Construct `L_fn` via `deficit_axial_step`.
  let ρ_fn (s : ℕ) : ℕ := ⌊(s : ℝ) * c_step / (2 * Llog)⌋₊
  have hsc_ge2 : ∀ s : ℕ, thresh / 4 ≤ s → (2 : ℝ) ≤ (s : ℝ) * c_step / (2 * Llog) := by
    intro s hs_lo
    have hs_ge_ceil : a_ceil ≤ s := by
      have hth : thresh / 4 = 2 * a_ceil := by dsimp only [thresh]; omega
      omega
    have hs_r : (T : ℝ) ^ a ≤ (s : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hs_ge_ceil)
    have hlog4 := hN1 T ht1
    have hL2 : Llog ≤ 2 * (Real.log (T : ℝ)) ^ 4 := by
      have : (Real.log (T : ℝ)) ^ 2 ≤ (Real.log (T : ℝ)) ^ 4 := pow_le_pow_right₀ hlogT_ge1 (by norm_num)
      linarith [hLlog_le]
    rw [le_div_iff₀ (by positivity)]
    have hmul : 4 * Llog ≤ (T : ℝ) ^ a * c_step := by
      have h1' := mul_le_mul_of_nonneg_right (show 4 * α_c * Llog ≤ 2 * (T : ℝ) ^ a by nlinarith) hcstep_pos.le
      have hc : 4 * α_c * Llog * c_step = 16 * Llog := by dsimp only [α_c]; field_simp [hcstep_pos.ne']; ring
      rw [hc] at h1'; linarith
    nlinarith [hs_r, hcstep_pos]
  have hstep_exists : ∀ s : ℕ, thresh / 4 ≤ s → s ≤ s_max →
      ∃ L_s : ℕ, 2 * ρ_fn s ≤ L_s ∧ L_s ≤ 4 * s ∧
        ∀ (j : Fin d) (sgn : Bool),
          let target := Function.update (0 : Site d) j (if sgn then (L_s : ℤ) else -(L_s : ℤ))
          ∃ ht : target ∈ Box d (6 * T),
            c_init / (Real.log (T : ℝ)) ^ 4 ≤
            (regionGraph (Box d (6 * T))).fkEventProb freePartition p_0 q
              (fun ω => (regionGraph (Box d (6 * T))).connRel freePartition ω
                ⟨0, zero_mem_Box d (6 * T)⟩ ⟨target, ht⟩) := by
    intro s hs_lo hs_hi
    have hs_ge_ceil : a_ceil ≤ s := by
      have hth : thresh / 4 = 2 * a_ceil := by dsimp only [thresh]; omega
      omega
    have hdef : Real.exp (-(Real.log (T : ℝ)) ^ 2) < infDeficitProb d s T (theta d p_m q / 4) p_0 q := by
      have hs_lt_r : s < r := by
        have : 1 ≤ r := le_trans (Nat.ceil_pos.mpr (by positivity)) hr_ge_ceil
        dsimp only [s_max] at hs_hi; omega
      exact infDeficitProb_gt_of_lt_rScale hs_ge_ceil hs_lt_r
    have hLlog_ge1 : 1 ≤ Llog := by
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      have hsq : 1 ≤ (Real.log (T : ℝ)) ^ 2 := one_le_pow₀ hlogT_ge1
      dsimp only [Llog]; linarith
    have hpm_sub_pos : 0 < p_0 - p_m := sub_pos.mpr hpm0
    have hclose : ((2 * ρ_fn s + 1 : ℝ) ^ d) / ((Box d s).card : ℝ) ≤
        (9 * (p_0 - p_m) * (theta d p_m q / 4) ^ 2) / Llog :=
      deficit_rho_close hd hcstep_pos (min_le_left _ _)
        ((min_le_right _ _).trans (by
          linarith [show 0 ≤ 9 * (p_0 - p_m) * (theta d p_m q / 4) ^ 2 by positivity]))
        (by positivity)
        hLlog_ge1 (hsc_ge2 s hs_lo)
    obtain ⟨L_s, hL1, hL2, hL_prob⟩ := deficit_axial_step hd (hs_hi.trans (hsmax_le_half.trans (Nat.div_le_self T 2)))
      hpm_pos hpm0 (lt_trans hp0p hpp1) hq hdef hclose
    refine ⟨L_s, hL1, hL2, fun j sgn => ?_⟩
    obtain ⟨ht, hpr⟩ := hL_prob j sgn
    refine ⟨ht, le_trans ?_ hpr⟩
    have hc_eq : c_init / (Real.log (T : ℝ)) ^ 4 =
        (9 * (p_0 - p_m) * (theta d p_m q / 4) ^ 2 / (2 * (Real.log (T : ℝ)) ^ 2)) ^ 2 := by
      dsimp only [c_init]; ring
    rw [hc_eq]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) hLlog_pos hLlog_le) 2
  let L_fn (s : ℕ) : ℕ :=
    if h : thresh / 4 ≤ s ∧ s ≤ s_max then (hstep_exists s h.1 h.2).choose else 1
  have hL_pos : ∀ s, 1 ≤ L_fn s := fun s => by
    dsimp only [L_fn]; split_ifs with h
    · have h1 := (hstep_exists s h.1 h.2).choose_spec.1
      have hρ1 : 1 ≤ ρ_fn s := Nat.cast_le (α := ℝ).mp (by
        have hfl := Nat.sub_one_lt_floor ((s : ℝ) * c_step / (2 * Llog)); push_cast; linarith [hsc_ge2 s h.1])
      omega
    · exact le_rfl
  have hL_le : ∀ s, thresh / 4 ≤ s → s ≤ s_max → L_fn s ≤ 4 * s := fun s hs1 hs2 => by
    rw [show L_fn s = (hstep_exists s hs1 hs2).choose from dif_pos ⟨hs1, hs2⟩]
    exact (hstep_exists s hs1 hs2).choose_spec.2.1
  have hL_lb : ∀ s, thresh / 4 ≤ s → s ≤ s_max → (s : ℝ) / α ≤ (L_fn s : ℝ) := fun s hs1 hs2 => by
    have hsp := (hstep_exists s hs1 hs2).choose_spec.1
    rw [show L_fn s = (hstep_exists s hs1 hs2).choose from dif_pos ⟨hs1, hs2⟩]
    have hρ_lb : (s : ℝ) * c_step / (4 * Llog) ≤ (ρ_fn s : ℝ) := by
      have hfl := Nat.sub_one_lt_floor ((s : ℝ) * c_step / (2 * Llog))
      have : (s : ℝ) * c_step / (4 * Llog) = ((s : ℝ) * c_step / (2 * Llog)) / 2 := by ring
      linarith [hsc_ge2 s hs1]
    have h2ρ : (s : ℝ) / α ≤ 2 * (ρ_fn s : ℝ) := by
      have : (s : ℝ) / α = (s : ℝ) * c_step / (4 * Llog) := by
        dsimp only [α, α_c]; field_simp [hcstep_pos.ne', hLlog_pos.ne']
      rw [this]; linarith
    exact h2ρ.trans (by exact_mod_cast hsp)
  have hL_far : ∀ s, thresh / 4 ≤ s → s ≤ s_max → M₀ + 2 * m + 1 ≤ L_fn s := fun s hs1 hs2 => by
    have hlb := hL_lb s hs1 hs2
    have hs_ge_ceil : a_ceil ≤ s := by
      have hth : thresh / 4 = 2 * a_ceil := by dsimp only [thresh]; omega
      omega
    have hs_r : (T : ℝ) ^ a ≤ (s : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hs_ge_ceil)
    have hM₀_le : (M₀ : ℝ) ≤ (T : ℝ) ^ g := Nat.floor_le (by positivity)
    have h2m_r : (2 * m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast h2m_M₀
    have hα_le : α ≤ 2 * α_c * (Real.log (T : ℝ)) ^ 4 := by
      have h24 : (Real.log (T : ℝ)) ^ 2 ≤ (Real.log (T : ℝ)) ^ 4 := pow_le_pow_right₀ hlogT_ge1 (by norm_num)
      have hL24 : Llog ≤ 2 * (Real.log (T : ℝ)) ^ 4 := hLlog_le.trans (mul_le_mul_of_nonneg_left h24 (by norm_num))
      dsimp only [α]
      calc α_c * Llog ≤ α_c * (2 * (Real.log (T : ℝ)) ^ 4) := mul_le_mul_of_nonneg_left hL24 hαc_pos.le
        _ = 2 * α_c * (Real.log (T : ℝ)) ^ 4 := by ring
    have hgap_r : 4 * α * (T : ℝ) ^ g ≤ (T : ℝ) ^ a := by
      calc 4 * α * (T : ℝ) ^ g
          ≤ (8 * α_c * (Real.log (T : ℝ)) ^ 4) * (T : ℝ) ^ g :=
            mul_le_mul_of_nonneg_right (by linarith [hα_le]) (Real.rpow_nonneg hT_pos.le g)
        _ ≤ (T : ℝ) ^ (a - g) * (T : ℝ) ^ g := mul_le_mul_of_nonneg_right (hN2 T ht2) (by positivity)
        _ = (T : ℝ) ^ a := by rw [← Real.rpow_add hT_pos, show a - g + g = a by ring]
    have h4M₀ : 4 * (M₀ : ℝ) ≤ (s : ℝ) / α := by
      rw [le_div_iff₀ (by linarith [hα_ge1])]
      calc 4 * (M₀ : ℝ) * α = 4 * α * (M₀ : ℝ) := by ring
        _ ≤ 4 * α * (T : ℝ) ^ g := mul_le_mul_of_nonneg_left hM₀_le (by linarith [hα_ge1])
        _ ≤ (T : ℝ) ^ a := hgap_r
        _ ≤ (s : ℝ) := hs_r
    have hM₀_ge2 : (2 : ℝ) ≤ (M₀ : ℝ) := by linarith [hN8 T ht8, hM₀_ge_half]
    exact Nat.cast_le (α := ℝ).mp (by push_cast; linarith)
  -- Uniform single-event error bounds (all `≤ C_ev * T^(-b_raw)`).
  have hdisc_T : disc hd T p' q ≤ C₁ * (T : ℝ) ^ (-(1 / 2 : ℝ)) := hdisc_p' T (by omega)
  have hEM_bd : ((inducedEdges (Box d M)).card : ℝ) ≤ (d : ℝ) * (3 : ℝ) ^ d * (T : ℝ) ^ ((d : ℝ) * h) := by
    have h1 : ((inducedEdges (Box d M)).card : ℝ) ≤ (d : ℝ) * (2 * (M : ℝ) + 1) ^ d := by
      have hnat := Nat.cast_le (α := ℝ).mpr (card_inducedEdges_Box_le d M)
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hnat
    have h2 : 2 * (M : ℝ) + 1 ≤ 3 * (T : ℝ) ^ h := by
      linarith [hN9 T ht9, Nat.floor_le (show 0 ≤ (T : ℝ) ^ h by positivity)]
    have hpow_eq : ((T : ℝ) ^ h) ^ d = (T : ℝ) ^ ((d : ℝ) * h) := by
      rw [← Real.rpow_natCast ((T : ℝ) ^ h) d, ← Real.rpow_mul hT_pos.le, mul_comm]
    calc ((inducedEdges (Box d M)).card : ℝ)
        ≤ (d : ℝ) * (2 * (M : ℝ) + 1) ^ d := h1
      _ ≤ (d : ℝ) * (3 * (T : ℝ) ^ h) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 d) (by positivity)
      _ = (d : ℝ) * ((3 : ℝ) ^ d * ((T : ℝ) ^ h) ^ d) := by rw [mul_pow]
      _ = (d : ℝ) * (3 : ℝ) ^ d * (T : ℝ) ^ ((d : ℝ) * h) := by rw [hpow_eq]; ring
  have hEM_disc_bd : ((inducedEdges (Box d M)).card : ℝ) * disc hd T p' q ≤
      (d : ℝ) * (3 : ℝ) ^ d * C₁ * (T : ℝ) ^ (-(1 / 2 - (d : ℝ) * h)) := by
    calc _ ≤ ((d : ℝ) * (3 : ℝ) ^ d * (T : ℝ) ^ ((d : ℝ) * h)) * (C₁ * (T : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul hEM_bd hdisc_T (disc_nonneg hd T hp'_pos.le hp'_lt1.le hq) (by positivity)
      _ = (d : ℝ) * (3 : ℝ) ^ d * C₁ * (T : ℝ) ^ (-(1 / 2 - (d : ℝ) * h)) := by
          rw [show -(1 / 2 - (d : ℝ) * h) = (d : ℝ) * h + -(1 / 2 : ℝ) by ring, Real.rpow_add hT_pos]; ring
  have hdisc_to_braw : (T : ℝ) ^ (-(1 / 2 - (d : ℝ) * h)) ≤ (T : ℝ) ^ (-b_raw) :=
    Real.rpow_le_rpow_of_exponent_le hT1_r (by
      have : b_raw ≤ 1 / 2 - (d : ℝ) * h := (min_le_right _ _).trans (min_le_left _ _); linarith)
  have herr_bc : ∀ (z₁ z₂ : Site d),
      (∃ s : ℕ, thresh / 4 ≤ s ∧ s ≤ s_max ∧ ∃ j : Fin d, (∀ i, i ≠ j → z₁ i = z₂ i) ∧ (z₂ j - z₁ j).natAbs = L_fn s) →
      1 - (regionGraph (Box d (10 * T))).fkEventProb freePartition p' q
        (ballConn (z₂ - z₁) (2 * m) (7 * T) (Box_subset_Box_lat (by omega))) ≤
      (T : ℝ) ^ (-b_raw) := by
    rintro z₁ z₂ ⟨s, hs1, hs2, j, hsame, hlen⟩
    have hpos_or_neg : z₂ - z₁ = Function.update (0 : Site d) j ((L_fn s : ℤ)) ∨
        z₂ - z₁ = Function.update (0 : Site d) j (-(L_fn s : ℤ)) := by
      have : z₂ j - z₁ j = (L_fn s : ℤ) ∨ z₂ j - z₁ j = -(L_fn s : ℤ) := by omega
      rcases this with hp | hn
      · left; funext i; by_cases hi : i = j
        · subst hi; simp [hp]
        · simp [hi, hsame i hi]
      · right; funext i; by_cases hi : i = j
        · subst hi; simp [hn]
        · simp [hi, hsame i hi]
    have hinit_bc : c_init / (Real.log (T : ℝ)) ^ 4 ≤
        (regionGraph (Box d (10 * T))).fkEventProb freePartition p_a q
          (ballConn (z₂ - z₁) m (6 * T) (Box_subset_Box_lat (by omega))) := by
      have hsgn := fun sgn : Bool => (hstep_exists s hs1 hs2).choose_spec.2.2 j sgn
      rw [show L_fn s = (hstep_exists s hs1 hs2).choose from dif_pos ⟨hs1, hs2⟩] at hpos_or_neg
      have hpr0 : ∃ ht : (z₂ - z₁) ∈ Box d (6 * T),
          c_init / (Real.log (T : ℝ)) ^ 4 ≤
          (regionGraph (Box d (6 * T))).fkEventProb freePartition p_0 q
            (fun ω => (regionGraph (Box d (6 * T))).connRel freePartition ω
              ⟨0, zero_mem_Box d (6 * T)⟩ ⟨z₂ - z₁, ht⟩) := by
        rcases hpos_or_neg with hp | hn
        · obtain ⟨ht, hp'⟩ := hsgn true; simp only [↓reduceIte] at ht hp'; rw [hp]; exact ⟨ht, hp'⟩
        · obtain ⟨ht, hp'⟩ := hsgn false; simp only [Bool.false_eq_true, ↓reduceIte] at ht hp'; rw [hn]; exact ⟨ht, hp'⟩
      obtain ⟨ht6, hprob0⟩ := hpr0
      have hprob_a := hprob0.trans (fkEventProb_mono_p' _ freePartition hp0_pos.le hp0a.le
        (hpab.le.trans hpb1.le) hq (fun ω₁ ω₂ hle hcr => connRel_mono_cfg _ freePartition hle hcr))
      have hprob_10 := hprob_a.trans (region_free_le_region_prob (Box_subset_Box_lat (by omega : 6 * T ≤ 10 * T))
        freePartition (lt_trans hp0_pos hp0a) (lt_trans hpab hpb1) hq
        (fun ω => (regionGraph (Box d (6 * T))).connRel freePartition ω ⟨0, zero_mem_Box d (6 * T)⟩ ⟨z₂ - z₁, ht6⟩)
        (fun ω₁ ω₂ hle hcr => connRel_mono_cfg _ freePartition hle hcr))
      refine hprob_10.trans (Finset.sum_le_sum fun ω _ => ?_)
      by_cases hcr : (regionGraph (Box d (6 * T))).connRel freePartition
          (resRegionCfg (Box_subset_Box_lat (by omega : 6 * T ≤ 10 * T)) ω)
          ⟨0, zero_mem_Box d (6 * T)⟩ ⟨z₂ - z₁, ht6⟩
      · have hbc : ballConn (z₂ - z₁) m (6 * T) (Box_subset_Box_lat (by omega)) ω :=
          ⟨⟨0, zero_mem_Box d (6 * T)⟩, ⟨z₂ - z₁, ht6⟩, zero_mem_Box d m,
            mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d m), hcr⟩
        rw [ite_eq_left hcr, ite_eq_left hbc]
      · rw [ite_eq_right hcr]; split_ifs
        · exact (regionGraph (Box d (10 * T))).fkProb_nonneg _ (lt_trans hp0_pos hp0a).le (lt_trans hpab hpb1).le hq0 ω
        · exact le_rfl
    have hamp_b := hamp T ht_amp (z₂ - z₁) hinit_bc
    have hmono_b := fkEventProb_mono_p' (regionGraph (Box d (10 * T))) freePartition
      (lt_trans hp0_pos (lt_trans hp0a hpab)).le hpb_lt_p'.le hp'_lt1.le hq
      (ballConn_inc (z₂ - z₁) (2 * m) (7 * T) (Box_subset_Box_lat (by omega)))
    have hpow : (T : ℝ) ^ (-c₂) ≤ (T : ℝ) ^ (-b_raw) :=
      Real.rpow_le_rpow_of_exponent_le hT1_r (by
        have : b_raw ≤ c₂ := (min_le_left _ _).trans (min_le_left _ _); linarith)
    linarith [hamp_b, hmono_b, hpow]
  have herr_arm : (1 : ℝ) - (regionGraph (Box d (M + T))).fkEventProb freePartition p' q
      (hasBallArmAt (0 : Site d) (2 * m) M (by
        intro w hw; rw [mem_translateRegion_iff] at hw
        exact Box_subset_Box_lat (Nat.le_add_right M T) (by simpa using hw))) ≤
      (C_h * (2 : ℝ) ^ c_h + (d : ℝ) * (3 : ℝ) ^ d * C₁) * (T : ℝ) ^ (-b_raw) := by
    have htr := wired_box_arm_transfer_free hd (by omega : m ≤ M) (by omega : 1 ≤ T) hp'_pos hp'_lt1 hq
    have hsubMT : translateRegion (0 : Site d) (Box d M) ⊆ Box d (M + T) := by
      intro w hw; rw [mem_translateRegion_iff] at hw
      exact Box_subset_Box_lat (Nat.le_add_right M T) (by simpa using hw)
    have hmono : (regionGraph (Box d (M + T))).fkEventProb freePartition p' q
          (hasBallArmAt (0 : Site d) m M hsubMT) ≤
        (regionGraph (Box d (M + T))).fkEventProb freePartition p' q
          (hasBallArmAt (0 : Site d) (2 * m) M hsubMT) := by
      unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h1 : hasBallArmAt (0 : Site d) m M hsubMT ω
      · obtain ⟨u, hum, ha⟩ := h1
        have h2 : hasBallArmAt (0 : Site d) (2 * m) M hsubMT ω :=
          ⟨u, translateBox_sub_translateBox (fun _ => by simp; omega) hum, ha⟩
        rw [ite_eq_left ⟨u, hum, ha⟩, ite_eq_left h2]
      · rw [ite_eq_right h1]; split_ifs
        · exact (regionGraph (Box d (M + T))).fkProb_nonneg _ hp'_pos.le hp'_lt1.le hq0 ω
        · exact le_rfl
    have hh_bd : hBox d m (M + T) p' q ≤ C_h * (2 : ℝ) ^ c_h * (T : ℝ) ^ (-b_raw) := by
      refine (hhBox m (M + T) hm1 (by omega)).trans ?_
      have hmp : (m : ℝ) ^ (-c_h) ≤ (2 : ℝ) ^ c_h * (T : ℝ) ^ (-(c_h * l)) := by
        calc (m : ℝ) ^ (-c_h) ≤ ((T : ℝ) ^ l / 2) ^ (-c_h) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hm_ge_half (by linarith)
          _ = (2 : ℝ) ^ c_h * (T : ℝ) ^ (-(c_h * l)) := by
              rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
                ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg,
                ← Real.rpow_mul hT_pos.le, show l * -c_h = -(c_h * l) by ring]; ring
      have hbr : (T : ℝ) ^ (-(c_h * l)) ≤ (T : ℝ) ^ (-b_raw) :=
        Real.rpow_le_rpow_of_exponent_le hT1_r (by
          have : b_raw ≤ c_h * l := (min_le_left _ _).trans (min_le_right _ _); linarith)
      calc C_h * (m : ℝ) ^ (-c_h) ≤ C_h * ((2 : ℝ) ^ c_h * (T : ℝ) ^ (-(c_h * l))) :=
            mul_le_mul_of_nonneg_left hmp hCh_pos.le
        _ ≤ C_h * ((2 : ℝ) ^ c_h * (T : ℝ) ^ (-b_raw)) := by gcongr
        _ = C_h * (2 : ℝ) ^ c_h * (T : ℝ) ^ (-b_raw) := by ring
    linarith [htr, hmono, hh_bd, hEM_disc_bd, mul_le_mul_of_nonneg_left hdisc_to_braw
      (show 0 ≤ (d : ℝ) * (3 : ℝ) ^ d * C₁ by positivity)]
  have h2m_le_M₀δ : 2 * m ≤ ⌊(M₀ : ℝ) ^ δ⌋₊ := by
    have h1 : (2 * m : ℝ) ≤ (M₀ : ℝ) ^ δ - 1 := by
      have hm_le : (m : ℝ) ≤ (T : ℝ) ^ l := Nat.floor_le (by positivity)
      have hM₀_d : (T : ℝ) ^ (g * δ) / 2 ≤ (M₀ : ℝ) ^ δ := by
        calc (T : ℝ) ^ (g * δ) / 2
            ≤ (T : ℝ) ^ (g * δ) / (2 : ℝ) ^ δ :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ_lt1.le).trans_eq (Real.rpow_one _))
          _ = ((T : ℝ) ^ g / 2) ^ δ := by
              rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hT_pos.le]
          _ ≤ (M₀ : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hM₀_ge_half hδ0.le
      have h8 : 8 * (T : ℝ) ^ l ≤ (T : ℝ) ^ (g * δ) :=
        (mul_le_mul_of_nonneg_right (hN5 T ht5) (by positivity)).trans_eq
          (by rw [← Real.rpow_add hT_pos, show g * δ - l + l = g * δ by ring])
      linarith [hN7 T ht7]
    exact Nat.le_floor (by push_cast; linarith [h1])
  have hMh_ge : (T : ℝ) ^ h / 4 ≤ ((M / 2 : ℕ) : ℝ) := by
    have hdiv : ∀ k : ℕ, (k : ℝ) / 2 - 1 ≤ ((k / 2 : ℕ) : ℝ) := fun k => by
      have hk : k < 2 * (k / 2 + 1) := by omega
      have hkr : (k : ℝ) < ((2 * (k / 2 + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hk
      push_cast at hkr; linarith
    have hM_fl : (T : ℝ) ^ h - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    linarith [hdiv M, hM_fl, hN9 T ht9]
  have hMh_pos : 1 ≤ M / 2 := by
    have h1 : (1 : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by linarith [hN9 T ht9, hMh_ge]
    exact_mod_cast h1
  have hthresh_le_Mhδ : thresh + 2 * m ≤ ⌊((M / 2 : ℕ) : ℝ) ^ δ⌋₊ := by
    have h1 : ((thresh + 2 * m : ℕ) : ℝ) ≤ ((M / 2 : ℕ) : ℝ) ^ δ - 1 := by
      have hMh_d : (T : ℝ) ^ (h * δ) / 4 ≤ ((M / 2 : ℕ) : ℝ) ^ δ := by
        calc (T : ℝ) ^ (h * δ) / 4
            ≤ (T : ℝ) ^ (h * δ) / (4 : ℝ) ^ δ :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ_lt1.le).trans_eq (Real.rpow_one _))
          _ = ((T : ℝ) ^ h / 4) ^ δ := by
              rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hT_pos.le]
          _ ≤ ((M / 2 : ℕ) : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hMh_ge hδ0.le
      have h64 : 64 * (T : ℝ) ^ a ≤ (T : ℝ) ^ (h * δ) :=
        (mul_le_mul_of_nonneg_right (hN6 T ht6) (by positivity)).trans_eq
          (by rw [← Real.rpow_add hT_pos, show h * δ - a + a = h * δ by ring])
      have ha_le : (a_ceil : ℝ) ≤ (T : ℝ) ^ a + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hm_le : (m : ℝ) ≤ (T : ℝ) ^ a := by
        have hl_le_a : l ≤ a := by
          have hgd : g * δ ≤ g := (mul_le_mul_of_nonneg_left hδ_lt1.le hg0.le).trans_eq (mul_one g)
          linarith [hl_hi, hg_hi, hgd, hg0, ha0]
        exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hT1_r hl_le_a)
      have hLHS : ((thresh + 2 * m : ℕ) : ℝ) = 8 * (a_ceil : ℝ) + 2 * (m : ℝ) := by
        have hth : thresh = 8 * a_ceil := rfl
        rw [hth]; push_cast; ring
      rw [hLHS]; linarith [hMh_d, h64, ha_le, hm_le, hN10 T ht10]
    exact Nat.le_floor (by
      have hsub : ((M / 2 : ℕ) : ℝ) ^ δ - 1 ≤ ((M / 2 : ℕ) : ℝ) ^ δ := by linarith
      exact h1.trans hsub)
  have hE_sub_M : ∀ r_s : ℕ, r_s ≤ M →
      2 * ((inducedEdges (Box d r_s)).card : ℝ) * (C₁ * (T : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      2 * (d : ℝ) * (3 : ℝ) ^ d * C₁ * (T : ℝ) ^ (-b_raw) := fun r_s hrs => by
    have hE_le : ((inducedEdges (Box d r_s)).card : ℝ) ≤ ((inducedEdges (Box d M)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card fun e he => by
        rcases Finset.mem_filter.mp he with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat hrs h1, h2⟩,
          Box_subset_Box_lat hrs hd'⟩)
    calc _ ≤ 2 * ((inducedEdges (Box d M)).card : ℝ) * (C₁ * (T : ℝ) ^ (-(1 / 2 : ℝ))) := by gcongr
      _ ≤ 2 * ((d : ℝ) * (3 : ℝ) ^ d * (T : ℝ) ^ ((d : ℝ) * h)) * (C₁ * (T : ℝ) ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = 2 * (d : ℝ) * (3 : ℝ) ^ d * C₁ * (T : ℝ) ^ (-(1 / 2 - (d : ℝ) * h)) := by
          rw [show -(1 / 2 - (d : ℝ) * h) = (d : ℝ) * h + -(1 / 2 : ℝ) by ring, Real.rpow_add hT_pos]; ring
      _ ≤ 2 * (d : ℝ) * (3 : ℝ) ^ d * C₁ * (T : ℝ) ^ (-b_raw) :=
          mul_le_mul_of_nonneg_left hdisc_to_braw (by positivity)
  have herr_U_M₀ : C₂ * (M₀ : ℝ) ^ (-(1 / 2 : ℝ)) +
      2 * ((inducedEdges (Box d M₀)).card : ℝ) * (C₁ * (T : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      (C₂ * (2 : ℝ) ^ (1 / 2 : ℝ) + 2 * (d : ℝ) * (3 : ℝ) ^ d * C₁) * (T : ℝ) ^ (-b_raw) := by
    have h1 : (M₀ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-b_raw) := by
      calc (M₀ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((T : ℝ) ^ g / 2) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hM₀_ge_half (by norm_num)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-(g / 2)) := by
            rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg,
              ← Real.rpow_mul hT_pos.le, show g * -(1 / 2 : ℝ) = -(g / 2) by ring]; ring
        _ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-b_raw) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1_r ?_) (by positivity)
            have : b_raw ≤ g / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
    linarith [mul_le_mul_of_nonneg_left h1 hC₂_pos.le, hE_sub_M M₀ hM₀_M]
  have herr_U_Mh : C₂ * ((M / 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) +
      2 * ((inducedEdges (Box d (M / 2))).card : ℝ) * (C₁ * (T : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      (C₂ * (2 : ℝ) ^ (1 / 2 : ℝ) * 2 + 2 * (d : ℝ) * (3 : ℝ) ^ d * C₁) * (T : ℝ) ^ (-b_raw) := by
    have h1 : ((M / 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (T : ℝ) ^ (-b_raw) := by
      calc ((M / 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((T : ℝ) ^ h / 4) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hMh_ge (by norm_num)
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-(h / 2)) := by
            rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_neg,
              ← Real.rpow_mul hT_pos.le, show h * -(1 / 2 : ℝ) = -(h / 2) by ring]; ring
        _ = 2 * (T : ℝ) ^ (-(h / 2)) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ 2 * (T : ℝ) ^ (-b_raw) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1_r ?_) (by norm_num)
            have : b_raw ≤ g / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
            have hhd : h * δ ≤ h := (mul_le_mul_of_nonneg_left hδ_lt1.le hh0.le).trans_eq (mul_one h)
            have : g ≤ h := by linarith [hg_hi, ha_hi, hhd, hh0, ha0]
            linarith
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * 2 := by
      linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [mul_le_mul_of_nonneg_left h1 hC₂_pos.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hT_pos.le (-b_raw))) hC₂_pos.le,
      hE_sub_M (M / 2) (Nat.div_le_self M 2)]
  -- Prove both assertions for arbitrary `x, y, Λ_in, Λ`.
  refine ⟨hM_le_T, ?_⟩
  intro x y hxy Λ_in Λ hin hbuf hM_le
  let hMx : translateRegion x (Box d M) ⊆ Λ :=
    (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf x (inBBox_self_left x y)).trans hin)
  let hMy : translateRegion y (Box d M) ⊆ Λ :=
    (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf y (inBBox_self_right x y)).trans hin)
  let connIn (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
    ∃ (hx : x ∈ Λ_in) (hy : y ∈ Λ_in),
      (regionGraph Λ_in).connRel freePartition (resRegionCfg hin ω) ⟨x, hx⟩ ⟨y, hy⟩
  have ht_pos : 1 ≤ thresh := by
    have : 1 ≤ a_ceil := Nat.ceil_pos.mpr (by positivity)
    dsimp only [thresh]; omega
  let ch := stationChain s_max thresh L_fn hL_pos hL_le ht_pos x y
  obtain ⟨hch_h, hch_l, hch_bb, hch_c, hch_len⟩ := stationChain_spec s_max thresh L_fn hL_pos hL_le ht_pos x y
  have hch_len_bd : (ch.length : ℝ) ≤ C_st * ((T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4) := by
    have hlog4_ge1 : 1 ≤ (Real.log (T : ℝ)) ^ 4 := one_le_pow₀ hlogT_ge1
    have hTb_ge1 : 1 ≤ (T : ℝ) ^ b := Real.one_le_rpow hT1_r hb_pos.le
    have haxis_le : ∀ j : Fin d,
        ((greedyAxisCoords s_max thresh L_fn hL_pos hL_le ht_pos (x j) (y j)).length : ℝ) ≤
        (4 + 4 * α_c + 64 * α_c) * ((T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4) := by
      intro j
      by_cases hfall : s_max < thresh / 4
      · have hl := greedyAxisCoords_length_fallback s_max thresh L_fn hL_pos hL_le ht_pos hfall (x j) (y j)
        have hdiv : (((y j - x j).natAbs / thresh : ℕ) : ℝ) ≤ (r : ℝ) * (T : ℝ) ^ b / (thresh : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (show 0 < thresh by omega))]
          exact le_trans (by exact_mod_cast Nat.div_mul_le_self (y j - x j).natAbs thresh) (hxy j)
        have hr_le_th : (r : ℝ) ≤ (thresh : ℝ) := by
          have : r ≤ thresh / 4 + 1 := by dsimp only [s_max] at hfall; omega
          exact_mod_cast (by omega : r ≤ thresh)
        have hquot : (r : ℝ) * (T : ℝ) ^ b / (thresh : ℝ) ≤ (T : ℝ) ^ b := by
          rw [div_le_iff₀ (by exact_mod_cast (show 0 < thresh by omega))]
          calc (r : ℝ) * (T : ℝ) ^ b = (T : ℝ) ^ b * (r : ℝ) := mul_comm _ _
            _ ≤ (T : ℝ) ^ b * (thresh : ℝ) := mul_le_mul_of_nonneg_left hr_le_th (by linarith [hTb_ge1])
        have hcr : ((greedyAxisCoords s_max thresh L_fn hL_pos hL_le ht_pos (x j) (y j)).length : ℝ) ≤
            2 + (T : ℝ) ^ b := (by exact_mod_cast hl : _ ≤ 2 + (((y j - x j).natAbs / thresh : ℕ) : ℝ)).trans (by linarith)
        have hp1 : (T : ℝ) ^ b ≤ (T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4 :=
          le_mul_of_one_le_right (by linarith [hTb_ge1]) hlog4_ge1
        have hp2 : (1 : ℝ) ≤ (T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4 := hTb_ge1.trans hp1
        have hα_nn : 0 ≤ (4 * α_c + 64 * α_c) * ((T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4) :=
          mul_nonneg (by linarith [hαc_pos]) (by linarith [hp2])
        linarith [hcr, hp1, hp2, hα_nn]
      · push Not at hfall
        have ht8 : 8 ≤ thresh := by have : 1 ≤ a_ceil := Nat.ceil_pos.mpr (by positivity); dsimp only [thresh]; omega
        have hl := greedyAxisCoords_length_big s_max thresh L_fn hL_pos hL_le ht8 hfall hα_ge1 hL_lb (x j) (y j)
        have hsmax_ge : (r : ℝ) / 2 ≤ (s_max : ℝ) := by
          have hr2 : 2 ≤ r := by
            have : 1 ≤ a_ceil := Nat.ceil_pos.mpr (by positivity)
            dsimp only [thresh] at hfall; dsimp only [s_max] at hfall ⊢; omega
          have hr2_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          have : (r : ℝ) - 1 = (s_max : ℝ) := by dsimp only [s_max]; rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
          linarith
        have hterm1 : α * ((y j - x j).natAbs : ℝ) / (s_max : ℝ) ≤ 4 * α_c * (T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4 := by
          have hs_pos : (0 : ℝ) < (s_max : ℝ) := by
            have hr1 : 1 ≤ r := by
              have : 1 ≤ a_ceil := Nat.ceil_pos.mpr (by positivity)
              dsimp only [thresh] at hfall; dsimp only [s_max] at hfall ⊢; omega
            have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
            linarith [hsmax_ge]
          have hα_nn : 0 ≤ α := by linarith [hα_ge1]
          have h1 : α * ((y j - x j).natAbs : ℝ) / (s_max : ℝ) ≤ 2 * α * (T : ℝ) ^ b := by
            rw [div_le_iff₀ hs_pos]
            calc α * ((y j - x j).natAbs : ℝ)
                ≤ α * ((r : ℝ) * (T : ℝ) ^ b) := mul_le_mul_of_nonneg_left (hxy j) hα_nn
              _ = α * (T : ℝ) ^ b * (r : ℝ) := by ring
              _ ≤ α * (T : ℝ) ^ b * (2 * (s_max : ℝ)) :=
                  mul_le_mul_of_nonneg_left (by linarith [hsmax_ge]) (mul_nonneg hα_nn (by linarith [hTb_ge1]))
              _ = 2 * α * (T : ℝ) ^ b * (s_max : ℝ) := by ring
          have hα_bd : α ≤ 2 * α_c * (Real.log (T : ℝ)) ^ 4 := by
            have h24 : (Real.log (T : ℝ)) ^ 2 ≤ (Real.log (T : ℝ)) ^ 4 := pow_le_pow_right₀ hlogT_ge1 (by norm_num)
            have hα2 : α ≤ 2 * α_c * (Real.log (T : ℝ)) ^ 2 := by
              calc α = α_c * Llog := rfl
                _ ≤ α_c * (2 * (Real.log (T : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hLlog_le hαc_pos.le
                _ = 2 * α_c * (Real.log (T : ℝ)) ^ 2 := by ring
            exact hα2.trans (mul_le_mul_of_nonneg_left h24 (by linarith [hαc_pos]))
          calc α * ((y j - x j).natAbs : ℝ) / (s_max : ℝ)
              ≤ 2 * α * (T : ℝ) ^ b := h1
            _ ≤ 2 * (2 * α_c * (Real.log (T : ℝ)) ^ 4) * (T : ℝ) ^ b :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_bd (by norm_num)) (by linarith [hTb_ge1])
            _ = 4 * α_c * (T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4 := by ring
        have hterm2 : 16 * α * Real.log (4 * (s_max : ℝ) + 1) ≤ 64 * α_c * (Real.log (T : ℝ)) ^ 4 := by
          have hlog_s : Real.log (4 * (s_max : ℝ) + 1) ≤ 2 * Real.log (T : ℝ) := by
            have h4s : 4 * (s_max : ℝ) + 1 ≤ (T : ℝ) ^ 2 := by
              have h1 : 4 * s_max + 1 ≤ 3 * T := by omega
              have h2 : 3 * T ≤ T * T := Nat.mul_le_mul_right T (by omega)
              have h3 : 4 * s_max + 1 ≤ T ^ 2 := by rw [sq]; exact h1.trans h2
              have h4 : ((4 * s_max + 1 : ℕ) : ℝ) ≤ ((T ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h3
              simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h4
            calc Real.log (4 * (s_max : ℝ) + 1) ≤ Real.log ((T : ℝ) ^ 2) :=
                  Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) s_max]) h4s
              _ = 2 * Real.log (T : ℝ) := by rw [Real.log_pow]; norm_num
          have hα_bd : α ≤ 2 * α_c * (Real.log (T : ℝ)) ^ 2 := by
            calc α = α_c * Llog := rfl
              _ ≤ α_c * (2 * (Real.log (T : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hLlog_le hαc_pos.le
              _ = 2 * α_c * (Real.log (T : ℝ)) ^ 2 := by ring
          have hlog34 : (Real.log (T : ℝ)) ^ 3 ≤ (Real.log (T : ℝ)) ^ 4 := pow_le_pow_right₀ hlogT_ge1 (by norm_num)
          have hlog_nn : 0 ≤ Real.log (4 * (s_max : ℝ) + 1) :=
            Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s_max])
          calc 16 * α * Real.log (4 * (s_max : ℝ) + 1)
              ≤ 16 * (2 * α_c * (Real.log (T : ℝ)) ^ 2) * (2 * Real.log (T : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hα_bd (by norm_num)) hlog_s hlog_nn
                  (mul_nonneg (by norm_num) (mul_nonneg (by linarith [hαc_pos]) (sq_nonneg _)))
            _ = 64 * α_c * (Real.log (T : ℝ)) ^ 3 := by ring
            _ ≤ 64 * α_c * (Real.log (T : ℝ)) ^ 4 :=
                mul_le_mul_of_nonneg_left hlog34 (by linarith [hαc_pos])
        have h1_le : (1 : ℝ) ≤ (T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4 :=
          hTb_ge1.trans (le_mul_of_one_le_right (by linarith [hTb_ge1]) hlog4_ge1)
        have ht2_le : 64 * α_c * (Real.log (T : ℝ)) ^ 4 ≤ 64 * α_c * ((T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4) := by
          have := mul_le_mul_of_nonneg_right hTb_ge1 (pow_nonneg (by linarith [hlogT_ge1] : 0 ≤ Real.log (T : ℝ)) 4)
          have := mul_le_mul_of_nonneg_left this (by linarith [hαc_pos] : 0 ≤ 64 * α_c)
          linarith
        linarith [hl, hterm1, hterm2, h1_le, ht2_le]
    have hsum_le : (∑ j : Fin d, ((greedyAxisCoords s_max thresh L_fn hL_pos hL_le ht_pos (x j) (y j)).length : ℝ)) ≤
        (d : ℝ) * ((4 + 4 * α_c + 64 * α_c) * ((T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4)) := by
      calc _ ≤ ∑ _j : Fin d, ((4 + 4 * α_c + 64 * α_c) * ((T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4)) :=
            Finset.sum_le_sum fun j _ => haxis_le j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : (ch.length : ℝ) ≤ 1 + ∑ j : Fin d,
        ((greedyAxisCoords s_max thresh L_fn hL_pos hL_le ht_pos (x j) (y j)).length : ℝ) := by
      exact_mod_cast hch_len
    have hprod_ge1 : 1 ≤ (T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4 :=
      hTb_ge1.trans (le_mul_of_one_le_right (by linarith [hTb_ge1]) hlog4_ge1)
    have h2d_nn : 0 ≤ (d : ℝ) * 2 * ((T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4) :=
      mul_nonneg (by positivity) (by linarith [hprod_ge1])
    have hC_eq : C_st * ((T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4) =
        (d : ℝ) * ((4 + 4 * α_c + 64 * α_c) * ((T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4)) +
        (d : ℝ) * 2 * ((T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4) +
        4 * ((T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4) := by
      dsimp only [C_st]; ring
    rw [hC_eq]; linarith [hcast, hsum_le, hprod_ge1, h2d_nn]
  have hassert2 : ∀ (ξ : Setoid {w : Site d // w ∈ Λ}),
      (∀ z : Site d, inBBox x y z →
        ∀ u v : {w : Site d // w ∈ Λ}, ξ.r u v →
          u = v ∨
          (u.1 ∉ translateRegion z (Box d (2 * T)) ∧ v.1 ∉ translateRegion z (Box d (2 * T)))) →
      (regionGraph Λ).fkEventProb ξ p' q
        (fun ω => hasArmAt x x M hMx ω ∧ hasArmAt y y M hMy ω ∧ ¬ connIn ω) ≤
      (T : ℝ) ^ (-b_err) := by
    intro ξ hξ_avoid
    let hbuf_in : ∀ z ∈ ch, translateRegion z (Box d (10 * T)) ⊆ Λ_in := fun z hz =>
      (translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hbuf z (hch_bb z hz))
    let badStat (z : Site d) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
      if hz : z ∈ ch then
        ¬ hasBallArmAt z (2 * m) M ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in z hz).trans hin)) ω ∨
        eventU z (2 * m) M₀ ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in z hz).trans hin)) ω ∨
        eventU z (thresh + 2 * m) (M / 2) ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in z hz).trans hin)) ω
      else False
    let badPair (p : Site d × Site d) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
      if h : p.1 ∈ ch ∧ p.2 ∈ ch ∧ isStationStep s_max thresh L_fn p.1 p.2 ∧
          (∃ s, thresh / 4 ≤ s ∧ s ≤ s_max ∧ ∃ j, (p.2 j - p.1 j).natAbs = L_fn s) then
        ¬ ballConnAt p.1 p.2 (2 * m) (7 * T)
          ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in p.1 h.1).trans hin)) ω
      else False
    have hcov : ∀ ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ},
        (hasArmAt x x M hMx ω ∧ hasArmAt y y M hMy ω ∧ ¬ connIn ω) →
        (∃ z ∈ ch, badStat z ω) ∨ (∃ p ∈ adjPairsList ch, badPair p ω) := by
      intro ω ⟨hax, hay, hno⟩
      by_contra hnone; push Not at hnone
      obtain ⟨hns, hnp⟩ := hnone
      have hres := stationChain_join hch_h hch_l hch_c h2m_M₀ hM₀_M hM_le
        hthresh_small hthresh_fit hL_far (fun s hs1 hs2 => by have := hL_le s hs1 hs2; omega) hbuf_in
        (resRegionCfg hin ω) hax hay
        (fun z hz => by
          have h1 := hns z hz; dsimp only [badStat] at h1; rw [dif_pos hz] at h1
          push Not at h1; exact h1.1)
        (fun z hz => by
          have h1 := hns z hz; dsimp only [badStat] at h1; rw [dif_pos hz] at h1
          push Not at h1; exact h1.2.1)
        (fun z hz => by
          have h1 := hns z hz; dsimp only [badStat] at h1; rw [dif_pos hz] at h1
          push Not at h1; exact h1.2.2)
        (fun p hp hz₁ hst hbig => by
          have hz₂ : p.2 ∈ ch := by
            -- `p ∈ adjPairs ch` implies `p.2 ∈ ch`.
            have : ∀ l : List (Site d), p ∈ adjPairsList l → p.2 ∈ l := fun l => by
              induction l with
              | nil => simp [adjPairsList]
              | cons a t ih =>
                cases t with
                | nil => simp [adjPairsList]
                | cons b t' =>
                  intro hm; rcases List.mem_cons.mp hm with rfl | ht
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (ih ht)
            exact this ch hp
          have h1 := hnp p hp; dsimp only [badPair] at h1
          rw [dif_pos ⟨hz₁, hz₂, hst, hbig⟩] at h1; push Not at h1; exact h1)
      exact hno hres
    have hprob_stat : ∀ z ∈ ch, (regionGraph Λ).fkEventProb ξ p' q (badStat z) ≤ C_ev * (T : ℝ) ^ (-b_raw) := by
      intro z hz
      have hz_bb := hch_bb z hz
      have h2T : translateRegion z (Box d (2 * T)) ⊆ Λ :=
        (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf z hz_bb).trans hin)
      have hMT : translateRegion z (Box d (M + T)) ⊆ Λ :=
        (translateBox_sub_translateBox (fun _ => by simp; omega)).trans h2T
      have hM₀T : translateRegion z (Box d (M₀ + T)) ⊆ Λ :=
        (translateBox_sub_translateBox (fun _ => by simp; omega)).trans h2T
      have hMhT : translateRegion z (Box d (M / 2 + T)) ⊆ Λ :=
        (translateBox_sub_translateBox (fun _ => by simp; omega)).trans h2T
      have hA : (regionGraph Λ).fkEventProb ξ p' q
          (fun ω => ¬ hasBallArmAt z (2 * m) M ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in z hz).trans hin)) ω) ≤
          (C_h * (2 : ℝ) ^ c_h + (d : ℝ) * (3 : ℝ) ^ d * C₁) * (T : ℝ) ^ (-b_raw) := by
        have hlb := fk_ball_arm_translate_lower (m := 2 * m) (M := M) (S := T) hMT ξ hp'_pos hp'_lt1 hq
        have hcompl : (regionGraph Λ).fkEventProb ξ p' q
            (fun ω => ¬ hasBallArmAt z (2 * m) M ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in z hz).trans hin)) ω) =
            1 - (regionGraph Λ).fkEventProb ξ p' q
              (hasBallArmAt z (2 * m) M ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in z hz).trans hin))) := by
          unfold fkEventProb
          have h1 := (regionGraph Λ).sum_fkProb_eq_one ξ hp'_pos.le hp'_lt1.le hq0
          have hsub_z : translateRegion z (Box d M) ⊆ Λ :=
            (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in z hz).trans hin)
          have hsum : (∑ ω, if ¬ hasBallArmAt z (2 * m) M hsub_z ω then (regionGraph Λ).fkProb ξ p' q ω else 0) +
              (∑ ω, if hasBallArmAt z (2 * m) M hsub_z ω then (regionGraph Λ).fkProb ξ p' q ω else 0) = 1 := by
            rw [← Finset.sum_add_distrib, ← h1]; refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases h : hasBallArmAt z (2 * m) M hsub_z ω <;> simp [h]
          have hL : (∑ ω, @ite ℝ (¬ hasBallArmAt z (2 * m) M hsub_z ω) (Classical.propDecidable _) ((regionGraph Λ).fkProb ξ p' q ω) 0) =
              (∑ ω, if ¬ hasBallArmAt z (2 * m) M hsub_z ω then (regionGraph Λ).fkProb ξ p' q ω else 0) :=
            Finset.sum_congr rfl fun ω _ => by by_cases h : hasBallArmAt z (2 * m) M hsub_z ω <;> simp [h]
          have hR : (∑ ω, @ite ℝ (hasBallArmAt z (2 * m) M hsub_z ω) (Classical.propDecidable _) ((regionGraph Λ).fkProb ξ p' q ω) 0) =
              (∑ ω, if hasBallArmAt z (2 * m) M hsub_z ω then (regionGraph Λ).fkProb ξ p' q ω else 0) :=
            Finset.sum_congr rfl fun ω _ => by by_cases h : hasBallArmAt z (2 * m) M hsub_z ω <;> simp [h]
          rw [hL, hR]; exact eq_sub_of_add_eq hsum
        linarith [hlb, herr_arm, hcompl]
      have hU0 : (regionGraph Λ).fkEventProb ξ p' q
          (eventU z (2 * m) M₀ ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in z hz).trans hin))) ≤
          (C₂ * (2 : ℝ) ^ (1 / 2 : ℝ) + 2 * (d : ℝ) * (3 : ℝ) ^ d * C₁) * (T : ℝ) ^ (-b_raw) := by
        have hle := fk_eventU_translate_le z (n := M₀) (S := T) (k := 2 * m) hM₀T ξ
          (fun u v hr => by
            rcases hξ_avoid z hz_bb u v hr with rfl | ⟨h1, h2⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨fun hm => h1 ((translateBox_sub_translateBox (fun _ => by simp; omega)) hm),
                fun hm => h2 ((translateBox_sub_translateBox (fun _ => by simp; omega)) hm)⟩))
          (fun hsub₀ ξ₀ hξ₀ => by
            have h0 := hU_p' M₀ T hM₀_pos (by omega) hsub₀ ξ₀ hξ₀
            have hsubM₀ : translateRegion (0 : Site d) (Box d M₀) ⊆ _ := fun w hw =>
              hsub₀ (Box_subset_Box_lat (Nat.le_add_right M₀ T) (by rw [mem_translateRegion_iff] at hw; simpa using hw))
            refine le_trans ?_ h0
            unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
            by_cases h1 : eventU (0 : Site d) (2 * m) M₀ hsubM₀ ω
            · rw [ite_eq_left h1, ite_eq_left (eventU_mono_k h2m_le_M₀δ (0 : Site d) hsubM₀ ω h1)]
            · rw [ite_eq_right h1]; split_ifs
              · exact (regionGraph _).fkProb_nonneg _ hp'_pos.le hp'_lt1.le hq0 ω
              · exact le_rfl)
        exact hle.trans herr_U_M₀
      have hUh : (regionGraph Λ).fkEventProb ξ p' q
          (eventU z (thresh + 2 * m) (M / 2) ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in z hz).trans hin))) ≤
          (C₂ * (2 : ℝ) ^ (1 / 2 : ℝ) * 2 + 2 * (d : ℝ) * (3 : ℝ) ^ d * C₁) * (T : ℝ) ^ (-b_raw) := by
        have hle := fk_eventU_translate_le z (n := M / 2) (S := T) (k := thresh + 2 * m) hMhT ξ
          (fun u v hr => by
            rcases hξ_avoid z hz_bb u v hr with rfl | ⟨h1, h2⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨fun hm => h1 ((translateBox_sub_translateBox (fun _ => by simp; omega)) hm),
                fun hm => h2 ((translateBox_sub_translateBox (fun _ => by simp; omega)) hm)⟩))
          (fun hsub₀ ξ₀ hξ₀ => by
            have h0 := hU_p' (M / 2) T hMh_pos (by omega) hsub₀ ξ₀ hξ₀
            have hsubMh : translateRegion (0 : Site d) (Box d (M / 2)) ⊆ _ := fun w hw =>
              hsub₀ (Box_subset_Box_lat (Nat.le_add_right (M / 2) T) (by rw [mem_translateRegion_iff] at hw; simpa using hw))
            refine le_trans ?_ h0
            unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
            by_cases h1 : eventU (0 : Site d) (thresh + 2 * m) (M / 2) hsubMh ω
            · rw [ite_eq_left h1, ite_eq_left (eventU_mono_k hthresh_le_Mhδ (0 : Site d) hsubMh ω h1)]
            · rw [ite_eq_right h1]; split_ifs
              · exact (regionGraph _).fkProb_nonneg _ hp'_pos.le hp'_lt1.le hq0 ω
              · exact le_rfl)
        exact hle.trans herr_U_Mh
      have hsubadd : (regionGraph Λ).fkEventProb ξ p' q (badStat z) ≤
          (regionGraph Λ).fkEventProb ξ p' q
            (fun ω => ¬ hasBallArmAt z (2 * m) M ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in z hz).trans hin)) ω) +
          (regionGraph Λ).fkEventProb ξ p' q
            (eventU z (2 * m) M₀ ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in z hz).trans hin))) +
          (regionGraph Λ).fkEventProb ξ p' q
            (eventU z (thresh + 2 * m) (M / 2) ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in z hz).trans hin))) := by
        unfold fkEventProb; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ω _ => ?_
        have hnn := (regionGraph Λ).fkProb_nonneg ξ hp'_pos.le hp'_lt1.le hq0 ω
        simp only [badStat, dif_pos hz]
        have hsubM : translateRegion z (Box d M) ⊆ Λ :=
          (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in z hz).trans hin)
        have hsubM₀ : translateRegion z (Box d M₀) ⊆ Λ :=
          (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in z hz).trans hin)
        have hsubMh : translateRegion z (Box d (M / 2)) ⊆ Λ :=
          (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in z hz).trans hin)
        by_cases h1 : ¬ hasBallArmAt z (2 * m) M hsubM ω <;>
          by_cases h2 : eventU z (2 * m) M₀ hsubM₀ ω <;>
          by_cases h3 : eventU z (thresh + 2 * m) (M / 2) hsubMh ω <;>
          simp [h1, h2, h3] <;> linarith
      dsimp only [C_ev]; linarith [hsubadd, hA, hU0, hUh, Real.rpow_nonneg hT_pos.le (-b_raw)]
    have hprob_pair : ∀ p ∈ adjPairsList ch, (regionGraph Λ).fkEventProb ξ p' q (badPair p) ≤ C_ev * (T : ℝ) ^ (-b_raw) := by
      intro p _
      by_cases hcond : p.1 ∈ ch ∧ p.2 ∈ ch ∧ isStationStep s_max thresh L_fn p.1 p.2 ∧
          (∃ s, thresh / 4 ≤ s ∧ s ≤ s_max ∧ ∃ j, (p.2 j - p.1 j).natAbs = L_fn s)
      · have ⟨hz₁, _, ⟨j, hsame, _⟩, ⟨s, hs1, hs2, j', hlen'⟩⟩ := hcond
        have hjj : j' = j := by
          by_contra hne
          have hz : p.2 j' - p.1 j' = 0 := by rw [hsame j' hne]; ring
          rw [hz] at hlen'; have := hL_pos s; omega
        subst hjj
        have hlb := fk_ballConnAt_lower_of_free (m := m) (T := T) (z₁ := p.1) (z₂ := p.2)
          ((hbuf_in p.1 hz₁).trans hin) ξ hp'_pos hp'_lt1 hq
        have hbc := herr_bc p.1 p.2 ⟨s, hs1, hs2, j', hsame, hlen'⟩
        have hcompl : (regionGraph Λ).fkEventProb ξ p' q (badPair p) =
            1 - (regionGraph Λ).fkEventProb ξ p' q
              (ballConnAt p.1 p.2 (2 * m) (7 * T) ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in p.1 hz₁).trans hin))) := by
          unfold fkEventProb
          have h1 := (regionGraph Λ).sum_fkProb_eq_one ξ hp'_pos.le hp'_lt1.le hq0
          have hsub_p : translateRegion p.1 (Box d (7 * T)) ⊆ Λ :=
            (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf_in p.1 hz₁).trans hin)
          have hsum : (∑ ω, if badPair p ω then (regionGraph Λ).fkProb ξ p' q ω else 0) +
              (∑ ω, if ballConnAt p.1 p.2 (2 * m) (7 * T) hsub_p ω then (regionGraph Λ).fkProb ξ p' q ω else 0) = 1 := by
            rw [← Finset.sum_add_distrib, ← h1]; refine Finset.sum_congr rfl fun ω _ => ?_
            simp only [badPair, dif_pos hcond]
            by_cases h : ballConnAt p.1 p.2 (2 * m) (7 * T) hsub_p ω <;> simp [h]
          have hL : (∑ ω, @ite ℝ (badPair p ω) (Classical.propDecidable _) ((regionGraph Λ).fkProb ξ p' q ω) 0) =
              (∑ ω, if badPair p ω then (regionGraph Λ).fkProb ξ p' q ω else 0) :=
            Finset.sum_congr rfl fun ω _ => by by_cases h : badPair p ω <;> simp [h]
          have hR : (∑ ω, @ite ℝ (ballConnAt p.1 p.2 (2 * m) (7 * T) hsub_p ω) (Classical.propDecidable _) ((regionGraph Λ).fkProb ξ p' q ω) 0) =
              (∑ ω, if ballConnAt p.1 p.2 (2 * m) (7 * T) hsub_p ω then (regionGraph Λ).fkProb ξ p' q ω else 0) :=
            Finset.sum_congr rfl fun ω _ => by by_cases h : ballConnAt p.1 p.2 (2 * m) (7 * T) hsub_p ω <;> simp [h]
          rw [hL, hR]; exact eq_sub_of_add_eq hsum
        have h1_le : (1 : ℝ) ≤ C_ev := by
          dsimp only [C_ev]
          have : 0 ≤ C_h * (2 : ℝ) ^ c_h + (d : ℝ) * (3 : ℝ) ^ d * C₁ + C₂ * (2 : ℝ) ^ (1 / 2 : ℝ) +
              2 * (d : ℝ) * (3 : ℝ) ^ d * C₁ + C₂ * (2 : ℝ) ^ (1 / 2 : ℝ) * 2 + 2 * (d : ℝ) * (3 : ℝ) ^ d * C₁ := by positivity
          linarith
        linarith [hlb, hbc, hcompl, mul_le_mul_of_nonneg_right h1_le (Real.rpow_nonneg hT_pos.le (-b_raw))]
      · have hzero : (regionGraph Λ).fkEventProb ξ p' q (badPair p) = 0 := by
          unfold fkEventProb; refine Finset.sum_eq_zero fun ω _ => ?_
          simp only [badPair, dif_neg hcond, ↓reduceIte]
        rw [hzero]; positivity
    -- Combine union bounds over `ch` and `adjPairs ch`.
    have hunion1 := fkEventProb_list_union_le' (regionGraph Λ) ξ hp'_pos.le hp'_lt1.le hq0 ch badStat
    have hunion2 := fkEventProb_list_union_le' (regionGraph Λ) ξ hp'_pos.le hp'_lt1.le hq0 (adjPairsList ch) badPair
    have hsum1 : (ch.map fun z => (regionGraph Λ).fkEventProb ξ p' q (badStat z)).sum ≤
        (ch.length : ℝ) * (C_ev * (T : ℝ) ^ (-b_raw)) := by
      have hlist : ∀ l : List (Site d), (∀ z ∈ l, (regionGraph Λ).fkEventProb ξ p' q (badStat z) ≤ C_ev * (T : ℝ) ^ (-b_raw)) →
          (l.map fun z => (regionGraph Λ).fkEventProb ξ p' q (badStat z)).sum ≤ (l.length : ℝ) * (C_ev * (T : ℝ) ^ (-b_raw)) := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ih =>
          intro hall; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [hall hd List.mem_cons_self, ih fun z hz => hall z (List.mem_cons_of_mem _ hz)]
      exact hlist ch hprob_stat
    have hsum2 : ((adjPairsList ch).map fun p => (regionGraph Λ).fkEventProb ξ p' q (badPair p)).sum ≤
        (ch.length : ℝ) * (C_ev * (T : ℝ) ^ (-b_raw)) := by
      have hlist : ∀ l : List (Site d × Site d), (∀ p ∈ l, (regionGraph Λ).fkEventProb ξ p' q (badPair p) ≤ C_ev * (T : ℝ) ^ (-b_raw)) →
          (l.map fun p => (regionGraph Λ).fkEventProb ξ p' q (badPair p)).sum ≤ (l.length : ℝ) * (C_ev * (T : ℝ) ^ (-b_raw)) := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ih =>
          intro hall; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [hall hd List.mem_cons_self, ih fun p hp => hall p (List.mem_cons_of_mem _ hp)]
      refine (hlist (adjPairsList ch) hprob_pair).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast adjPairsList_length_le ch) (by positivity)
    have hle_sum : (regionGraph Λ).fkEventProb ξ p' q
        (fun ω => hasArmAt x x M hMx ω ∧ hasArmAt y y M hMy ω ∧ ¬ connIn ω) ≤
        (regionGraph Λ).fkEventProb ξ p' q (fun ω => ∃ z ∈ ch, badStat z ω) +
        (regionGraph Λ).fkEventProb ξ p' q (fun ω => ∃ p ∈ adjPairsList ch, badPair p ω) := by
      unfold fkEventProb; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hnn := (regionGraph Λ).fkProb_nonneg ξ hp'_pos.le hp'_lt1.le hq0 ω
      by_cases he : hasArmAt x x M hMx ω ∧ hasArmAt y y M hMy ω ∧ ¬ connIn ω
      · rw [ite_eq_left he]
        rcases hcov ω he with h1 | h2
        · rw [ite_eq_left h1]; split_ifs <;> linarith
        · rw [ite_eq_left h2]; split_ifs <;> linarith
      · rw [ite_eq_right he]; split_ifs <;> linarith
    have htot_bd : 2 * (ch.length : ℝ) * (C_ev * (T : ℝ) ^ (-b_raw)) ≤ (T : ℝ) ^ (-b_err) := by
      have h12 := hN12 T ht12
      have hb_le : b ≤ b_raw / 4 := min_le_left _ _
      calc 2 * (ch.length : ℝ) * (C_ev * (T : ℝ) ^ (-b_raw))
          ≤ 2 * (C_st * ((T : ℝ) ^ b * (Real.log (T : ℝ)) ^ 4)) * (C_ev * (T : ℝ) ^ (-b_raw)) := by gcongr
        _ = (2 * C_ev * C_st * (Real.log (T : ℝ)) ^ 4) * (T : ℝ) ^ (b - b_raw) := by
            rw [Real.rpow_sub hT_pos, Real.rpow_neg hT_pos.le]; ring
        _ ≤ (T : ℝ) ^ (b_raw / 2) * (T : ℝ) ^ (b - b_raw) :=
            mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hT_pos.le _)
        _ = (T : ℝ) ^ (b - b_raw / 2) := by
            rw [← Real.rpow_add hT_pos]; congr 1; ring
        _ ≤ (T : ℝ) ^ (-b_err) := Real.rpow_le_rpow_of_exponent_le hT1_r (by dsimp only [b_err]; linarith)
    linarith [hle_sum, hunion1, hunion2, hsum1, hsum2, htot_bd]
  -- Prove assertion (1) in free law at `p_+` (in fact already at `p' ≤ p_+`!) by FKG.
  refine ⟨?_, hassert2⟩
  have hfree_arm : ∀ (w : Site d) (hw : inBBox x y w),
      let hMw : translateRegion w (Box d M) ⊆ Λ :=
        (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf w hw).trans hin)
      theta d p_m q / 2 ≤ (regionGraph Λ).fkEventProb freePartition p' q (hasArmAt w w M hMw) := by
    intro w hw hMw
    have hMT : translateRegion w (Box d (M + T)) ⊆ Λ :=
      (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hbuf w hw).trans hin)
    have h0 := free_origin_arm_ge_theta_sub_disc (M := M) hd (by omega : 1 ≤ T) hp'_pos le_rfl hp'_lt1 hq
    have hθ_mono : theta d p_m q ≤ theta d p' q :=
      theta_mono_p d hpm_pos.le (lt_trans hpm0 hp0_lt_p').le hp'_lt1.le hq
    have hdisc_half : ((inducedEdges (Box d M)).card : ℝ) * disc hd T p' q ≤ theta d p_m q / 2 := by
      have h11 := hN11 T ht11
      have hmul : (d : ℝ) * (3 : ℝ) ^ d * C₁ ≤ theta d p_m q / 2 * (T : ℝ) ^ (1 / 2 - (d : ℝ) * h) := by
        have := mul_le_mul_of_nonneg_left h11 (show 0 ≤ theta d p_m q / 2 by positivity)
        have hc : theta d p_m q / 2 * (2 * (d : ℝ) * (3 : ℝ) ^ d * C₁ / theta d p_m q) =
            (d : ℝ) * (3 : ℝ) ^ d * C₁ := by field_simp [hθm_pos.ne']
        rw [hc] at this; exact this
      have hinv := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hT_pos.le (-(1 / 2 - (d : ℝ) * h)))
      have hc : (T : ℝ) ^ (1 / 2 - (d : ℝ) * h) * (T : ℝ) ^ (-(1 / 2 - (d : ℝ) * h)) = 1 := by
        rw [← Real.rpow_add hT_pos, add_neg_cancel, Real.rpow_zero]
      rw [mul_assoc (theta d p_m q / 2), hc, mul_one] at hinv
      exact hEM_disc_bd.trans hinv
    have hball0 : ∀ {z : Site d} {Λ' : Finset (Site d)} (hz : translateRegion z (Box d M) ⊆ Λ')
        (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ'}),
        hasBallArmAt z 0 M hz ω ↔ hasArmAt z z M hz ω := fun {z Λ'} hz ω => by
      constructor
      · rintro ⟨u, hu0, ha⟩
        have heq : u = z := by
          funext j; have := mem_Box_iff.mp (mem_translateRegion_iff.mp hu0) j
          simp only [Pi.sub_apply] at this; omega
        exact heq ▸ ha
      · intro ha; exact ⟨z, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d 0), ha⟩
    have htr : (regionGraph (Box d (M + T))).fkEventProb freePartition p' q
          (hasArmAt (0 : Site d) (0 : Site d) M (by
            intro u hu; rw [mem_translateRegion_iff] at hu
            exact Box_subset_Box_lat (Nat.le_add_right M T) (by simpa using hu))) ≤
        (regionGraph Λ).fkEventProb freePartition p' q (hasArmAt w w M hMw) := by
      have h1 := fk_ball_arm_translate_lower (m := 0) (M := M) (S := T) hMT freePartition hp'_pos hp'_lt1 hq
      have heq1 : (regionGraph (Box d (M + T))).fkEventProb freePartition p' q
            (hasArmAt (0 : Site d) (0 : Site d) M (by
              intro u hu; rw [mem_translateRegion_iff] at hu
              exact Box_subset_Box_lat (Nat.le_add_right M T) (by simpa using hu))) =
          (regionGraph (Box d (M + T))).fkEventProb freePartition p' q
            (hasBallArmAt (0 : Site d) 0 M (by
              intro u hu; rw [mem_translateRegion_iff] at hu
              exact Box_subset_Box_lat (Nat.le_add_right M T) (by simpa using hu))) := by
        unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
        have hsub0 : translateRegion (0 : Site d) (Box d M) ⊆ Box d (M + T) := by
          intro u hu; rw [mem_translateRegion_iff] at hu
          exact Box_subset_Box_lat (Nat.le_add_right M T) (by simpa using hu)
        have hiff := hball0 (z := (0 : Site d)) hsub0 ω
        by_cases h : hasArmAt (0 : Site d) (0 : Site d) M hsub0 ω
        · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h)]
      have heq2 : (regionGraph Λ).fkEventProb freePartition p' q
            (hasBallArmAt w 0 M (fun u hu => by
              rw [mem_translateRegion_iff] at hu
              exact hMT (mem_translateRegion_iff.mpr (Box_subset_Box_lat (Nat.le_add_right M T) hu)))) =
          (regionGraph Λ).fkEventProb freePartition p' q (hasArmAt w w M hMw) := by
        unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
        have hiff := hball0 hMw ω
        by_cases h : hasBallArmAt w 0 M hMw ω
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      exact heq1.trans_le (h1.trans_eq heq2)
    linarith [h0, hθ_mono, hdisc_half, htr]
  -- Apply FKG to `hasArmAt x x M` and `hasArmAt y y M`, subtract assertion (2) at `ξ = freePartition`.
  have hax_lb := hfree_arm x (inBBox_self_left x y)
  have hay_lb := hfree_arm y (inBBox_self_right x y)
  have hcov_fkg : (regionGraph Λ).fkEventProb freePartition p' q (hasArmAt x x M hMx) *
      (regionGraph Λ).fkEventProb freePartition p' q (hasArmAt y y M hMy) ≤
      (regionGraph Λ).fkEventProb freePartition p' q (fun ω => hasArmAt x x M hMx ω ∧ hasArmAt y y M hMy ω) := by
    let f1 : Config {e : LatticeEdge d // e ∈ inducedEdges Λ} → ℝ := fun ω => if hasArmAt x x M hMx ω then 1 else 0
    let f2 : Config {e : LatticeEdge d // e ∈ inducedEdges Λ} → ℝ := fun ω => if hasArmAt y y M hMy ω then 1 else 0
    have hf1 : IsIncreasing f1 := fun ω₁ ω₂ hle => by
      dsimp only [f1]; by_cases h1 : hasArmAt x x M hMx ω₁
      · rw [ite_eq_left h1, ite_eq_left (hasArmAt_inc x x M hMx ω₁ ω₂ hle h1)]
      · rw [ite_eq_right h1]; split_ifs <;> norm_num
    have hf2 : IsIncreasing f2 := fun ω₁ ω₂ hle => by
      dsimp only [f2]; by_cases h2 : hasArmAt y y M hMy ω₁
      · rw [ite_eq_left h2, ite_eq_left (hasArmAt_inc y y M hMy ω₁ ω₂ hle h2)]
      · rw [ite_eq_right h2]; split_ifs <;> norm_num
    have hfkg := (regionGraph Λ).fk_fkg freePartition hp'_pos.le hp'_lt1.le hq hf1 hf2
    unfold fkCov fkExpect at hfkg
    unfold fkEventProb
    have hE1 : ∑ ω, (regionGraph Λ).fkProb freePartition p' q ω * f1 ω =
        ∑ ω, if hasArmAt x x M hMx ω then (regionGraph Λ).fkProb freePartition p' q ω else 0 :=
      Finset.sum_congr rfl fun ω _ => by dsimp only [f1]; by_cases h : hasArmAt x x M hMx ω <;> simp [h]
    have hE2 : ∑ ω, (regionGraph Λ).fkProb freePartition p' q ω * f2 ω =
        ∑ ω, if hasArmAt y y M hMy ω then (regionGraph Λ).fkProb freePartition p' q ω else 0 :=
      Finset.sum_congr rfl fun ω _ => by dsimp only [f2]; by_cases h : hasArmAt y y M hMy ω <;> simp [h]
    have hE12 : ∑ ω, (regionGraph Λ).fkProb freePartition p' q ω * (f1 ω * f2 ω) =
        ∑ ω, if hasArmAt x x M hMx ω ∧ hasArmAt y y M hMy ω then (regionGraph Λ).fkProb freePartition p' q ω else 0 :=
      Finset.sum_congr rfl fun ω _ => by
        dsimp only [f1, f2]
        by_cases h1 : hasArmAt x x M hMx ω <;> by_cases h2 : hasArmAt y y M hMy ω <;> simp [h1, h2]
    rw [hE1, hE2, hE12] at hfkg
    have hsub : (∑ ω, if hasArmAt x x M hMx ω then (regionGraph Λ).fkProb freePartition p' q ω else 0) *
        (∑ ω, if hasArmAt y y M hMy ω then (regionGraph Λ).fkProb freePartition p' q ω else 0) ≤
        (∑ ω, if hasArmAt x x M hMx ω ∧ hasArmAt y y M hMy ω then (regionGraph Λ).fkProb freePartition p' q ω else 0) :=
      sub_nonneg.mp hfkg
    refine le_trans ?_ (hsub.trans ?_)
    · refine mul_le_mul (Finset.sum_le_sum fun ω _ => by by_cases h : hasArmAt x x M hMx ω <;> simp [h])
        (Finset.sum_le_sum fun ω _ => by by_cases h : hasArmAt y y M hMy ω <;> simp [h])
        (Finset.sum_nonneg fun ω _ => by split_ifs; exact (regionGraph Λ).fkProb_nonneg _ hp'_pos.le hp'_lt1.le hq0 ω; exact le_rfl)
        (Finset.sum_nonneg fun ω _ => by split_ifs; exact (regionGraph Λ).fkProb_nonneg _ hp'_pos.le hp'_lt1.le hq0 ω; exact le_rfl)
    · refine Finset.sum_le_sum fun ω _ => by
        by_cases h1 : hasArmAt x x M hMx ω <;> by_cases h2 : hasArmAt y y M hMy ω <;> simp [h1, h2]
  have hbad_free := hassert2 freePartition (fun _ _ _ _ hr => Or.inl hr)
  have hsub_free : (regionGraph Λ).fkEventProb freePartition p' q (fun ω => hasArmAt x x M hMx ω ∧ hasArmAt y y M hMy ω) ≤
      (regionGraph Λ).fkEventProb freePartition p' q connIn +
      (regionGraph Λ).fkEventProb freePartition p' q (fun ω => hasArmAt x x M hMx ω ∧ hasArmAt y y M hMy ω ∧ ¬ connIn ω) := by
    unfold fkEventProb; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hnn := (regionGraph Λ).fkProb_nonneg freePartition hp'_pos.le hp'_lt1.le hq0 ω
    by_cases h1 : hasArmAt x x M hMx ω ∧ hasArmAt y y M hMy ω <;> by_cases hc : connIn ω
    · rw [ite_eq_left h1, ite_eq_left hc, ite_eq_right (fun h => h.2.2 hc), add_zero]
    · rw [ite_eq_left h1, ite_eq_right hc, ite_eq_left ⟨h1.1, h1.2, hc⟩, zero_add]
    · rw [ite_eq_right h1]; split_ifs <;> linarith
    · rw [ite_eq_right h1]; split_ifs <;> linarith
  have hberr_small : (T : ℝ) ^ (-b_err) ≤ (theta d p_m q) ^ 2 / 8 := by
    have h13 := hN13 T ht13
    rw [Real.rpow_neg hT_pos.le, ← one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hT_pos _) (by norm_num)]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (theta d p_m q) ^ 2)).mp h13
    linarith
  have hconn_p' : c_link ≤ (regionGraph Λ).fkEventProb freePartition p' q connIn := by
    dsimp only [c_link]
    have hprod : (theta d p_m q / 2) * (theta d p_m q / 2) ≤
        (regionGraph Λ).fkEventProb freePartition p' q (hasArmAt x x M hMx) *
        (regionGraph Λ).fkEventProb freePartition p' q (hasArmAt y y M hMy) :=
      mul_le_mul hax_lb hay_lb (by positivity) (by linarith [hax_lb, show (0 : ℝ) ≤ theta d p_m q / 2 by positivity])
    linarith [hprod, hcov_fkg, hsub_free, hbad_free, hberr_small]
  exact hconn_p'.trans (fkEventProb_mono_p' (regionGraph Λ) freePartition hp'_pos.le hp'_lt_pp.le hpp1.le hq
    (fun ω₁ ω₂ hle ⟨hx, hy, hcr⟩ => ⟨hx, hy, connRel_mono_cfg _ freePartition (fun e => hle _) hcr⟩))

end FkSlab
