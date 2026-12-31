import FkSlab.LinksMain

/-!
# §3 Lemma `links` and §4 Case 1 Seed Event (`\eqref{seed}`)

This module completes:
1. `stationChain`: concatenates `greedyAxisCoords` across all `d` axes from `x` to `y`,
   preserving the bounding box, classifying every step as either a big axial step (`L s`)
   or a residual step (`≤ 8 * ⌈T^a⌉`), and bounding total step count by
   `C * (T^b * (log T)^3 + (log T)^4)`.
2. `lemma_links` (§3 *Joins*):
   given `pc d q < p_m < p_0 < p_+ < 1`, there exist `p' ∈ (p_0, p_+)`, `b > 0`, `c_link > 0`,
   and `T₀ : ℕ` such that for all `T ≥ T₀`, setting `r = rScale d a (θ(p_m)/4) p_0 q T`,
   `M = ⌊T^h⌋`, and any `x, y : Site d` with `‖x - y‖_∞ ≤ r * T^b`:
   - For any `Λ_in ⊆ Λ` containing `z + B_{40T}` for every `z` in the axis-aligned bounding box
     of `x, y`:
     1. At `p_+` free on `Λ`: `c_link ≤ φ^0_{Λ, p_+, q}(x ↔ y in Λ_in)`.
     2. At `p'` with any `ξ` on `Λ` avoiding every `z + B_{2T}` in the bounding box:
        `φ^ξ_{Λ, p', q}(arm_M(x) ∧ arm_M(y) ∧ ¬(x ↔ y in Λ_in)) ≤ T^(-b_err)`.
3. `case1_seed` (§4 Case 1): when `10^4 * T ≤ r(T) * T^b`, setting `n = 1000 * T` gives
   `φ^1_{B_{N_ext}, p', q}(G_n(0.9, θ(p'))) ≥ 1 - ε` uniformly in `N_ext ≥ 2n`.
-/

namespace FkSlab

open FinGraph

/-! ### 1. Multi-axis station chain -/

/-- Axis-aligned bounding box membership: every coordinate of `z` lies in `[min (x j) (y j), max (x j) (y j)]`. -/
def inBBox {d : ℕ} (x y z : Site d) : Prop :=
  ∀ j : Fin d, min (x j) (y j) ≤ z j ∧ z j ≤ max (x j) (y j)

lemma inBBox_self_left {d : ℕ} (x y : Site d) : inBBox x y x :=
  fun j => ⟨min_le_left _ _, le_max_left _ _⟩

lemma inBBox_self_right {d : ℕ} (x y : Site d) : inBBox x y y :=
  fun j => ⟨min_le_right _ _, le_max_right _ _⟩

lemma inBBox_mem_Box {d R : ℕ} {x y z : Site d} (hx : x ∈ Box d R) (hy : y ∈ Box d R)
    (hz : inBBox x y z) : z ∈ Box d R := by
  rw [mem_Box_iff] at hx hy ⊢
  intro j; have h1 := hx j; have h2 := hy j; have h3 := hz j
  constructor <;> omega

lemma inBBox_dist_le {d : ℕ} {x y z : Site d} (hz : inBBox x y z) (j : Fin d) :
    (z j - x j).natAbs ≤ (y j - x j).natAbs := by
  have h := hz j; omega

/-- Prefix site changing coordinates `< k` from `x` to `y`. -/
private def mixSite {d : ℕ} (x y : Site d) (k : ℕ) : Site d :=
  fun j => if j.val < k then y j else x j

/-- Build the multi-axis station chain from `x` to `y` across coordinates `0, ..., d - 1`. -/
noncomputable def stationChain {d : ℕ} (s_max thresh : ℕ) (L : ℕ → ℕ)
    (hL_pos : ∀ s, 1 ≤ L s) (hL_le : ∀ s, thresh / 4 ≤ s → s ≤ s_max → L s ≤ 4 * s) (ht_pos : 1 ≤ thresh)
    (x y : Site d) : List (Site d) :=
  let rec go (k : ℕ) : List (Site d) :=
    match k with
    | 0 => [x]
    | k' + 1 =>
      if hk : k' < d then
        let j : Fin d := ⟨k', hk⟩
        let base := mixSite x y k'
        let seg := (greedyAxisCoords s_max thresh L hL_pos hL_le ht_pos (x j) (y j)).map
          (fun c => Function.update base j c)
        go k' ++ seg.tail
      else go k'
  go d

/-- Step predicate for consecutive stations in `stationChain`. -/
def isStationStep {d : ℕ} (s_max thresh : ℕ) (L : ℕ → ℕ) (u v : Site d) : Prop :=
  ∃ j : Fin d,
    (∀ i : Fin d, i ≠ j → u i = v i) ∧
    ((∃ s : ℕ, thresh / 4 ≤ s ∧ s ≤ s_max ∧ (v j - u j).natAbs = L s) ∨
     (1 ≤ (v j - u j).natAbs ∧ (v j - u j).natAbs ≤ thresh))

private lemma mixSite_zero {d : ℕ} (x y : Site d) : mixSite x y 0 = x := by
  funext j; simp [mixSite]

private lemma mixSite_full {d : ℕ} (x y : Site d) : mixSite x y d = y := by
  funext j; simp [mixSite, j.isLt]

private lemma mixSite_update_eq {d : ℕ} (x y : Site d) {k' : ℕ} (hk : k' < d) :
    Function.update (mixSite x y k') ⟨k', hk⟩ (y ⟨k', hk⟩) = mixSite x y (k' + 1) := by
  funext i; dsimp only [mixSite]
  by_cases hi : i = ⟨k', hk⟩
  · subst hi; simp
  · rw [Function.update_of_ne hi]
    have hne : i.val ≠ k' := fun h => hi (Fin.ext h)
    by_cases hlt : i.val < k'
    · dsimp only [mixSite]; rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
    · dsimp only [mixSite]; rw [if_neg hlt, if_neg (show ¬ i.val < k' + 1 by omega)]

private lemma mixSite_update_self {d : ℕ} (x y : Site d) {k' : ℕ} (hk : k' < d) :
    Function.update (mixSite x y k') ⟨k', hk⟩ (x ⟨k', hk⟩) = mixSite x y k' := by
  funext i; dsimp only [mixSite]
  by_cases hi : i = ⟨k', hk⟩
  · subst hi; simp
  · rw [Function.update_of_ne hi]
    rfl

private lemma list_isChain_append_tail {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α} {a : α}
    (h1 : l₁.IsChain R) (h2 : l₂.IsChain R)
    (hl1 : l₁.getLast? = some a) (hl2 : l₂.head? = some a) :
    (l₁ ++ l₂.tail).IsChain R := by
  cases l₂ with
  | nil => simp at hl2
  | cons hd tl =>
    simp only [List.head?_cons, Option.some.injEq] at hl2; subst hl2
    rw [List.tail_cons]
    cases tl with
    | nil => simpa using h1
    | cons hd2 tl2 =>
      have hrel : R hd hd2 := (List.isChain_cons_cons.mp h2).1
      have ht2 : (hd2 :: tl2).IsChain R := (List.isChain_cons_cons.mp h2).2
      exact h1.append ht2 (fun x hx y hy => by
        rw [hl1] at hx; simp only [Option.mem_def, Option.some.injEq] at hx; subst hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
        exact hrel)

/-- Complete specification of `stationChain`. -/
lemma stationChain_spec {d : ℕ} (s_max thresh : ℕ) (L : ℕ → ℕ)
    (hL_pos : ∀ s, 1 ≤ L s) (hL_le : ∀ s, thresh / 4 ≤ s → s ≤ s_max → L s ≤ 4 * s) (ht_pos : 1 ≤ thresh)
    (x y : Site d) :
    let ch := stationChain s_max thresh L hL_pos hL_le ht_pos x y
    ch.head? = some x ∧
    ch.getLast? = some y ∧
    (∀ z ∈ ch, inBBox x y z) ∧
    ch.IsChain (isStationStep s_max thresh L) ∧
    ch.length ≤ 1 + ∑ j : Fin d, (greedyAxisCoords s_max thresh L hL_pos hL_le ht_pos (x j) (y j)).length := by
  let go := stationChain.go s_max thresh L hL_pos hL_le ht_pos x y
  have hgo : ∀ k ≤ d,
      (go k).head? = some x ∧
      (go k).getLast? = some (mixSite x y k) ∧
      (∀ z ∈ go k, inBBox x y z) ∧
      (go k).IsChain (isStationStep s_max thresh L) ∧
      (go k).length ≤ 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < k),
        (greedyAxisCoords s_max thresh L hL_pos hL_le ht_pos (x j) (y j)).length := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨rfl, ?_, fun z hz => by simp [go, stationChain.go] at hz; subst hz; exact inBBox_self_left z y,
        List.isChain_singleton _, by simp [go, stationChain.go]⟩
      simp [go, stationChain.go, mixSite_zero]
    | succ k' ih =>
      intro hk1
      have hk : k' < d := Nat.lt_of_succ_le hk1
      obtain ⟨hh, hl, hb, hc, hlen⟩ := ih (Nat.le_of_succ_le hk1)
      let j : Fin d := ⟨k', hk⟩
      let coords := greedyAxisCoords s_max thresh L hL_pos hL_le ht_pos (x j) (y j)
      let seg := coords.map (fun c => Function.update (mixSite x y k') j c)
      have hgo_eq : go (k' + 1) = go k' ++ seg.tail := by
        simp [go, stationChain.go, hk, j, coords, seg]
      have hseg_head : seg.head? = some (mixSite x y k') := by
        simp only [seg, List.head?_map, coords,
          greedyAxisCoords_head s_max thresh L hL_pos hL_le ht_pos (x j) (y j),
          Option.map_some]
        exact congrArg some (mixSite_update_self x y hk)
      have hseg_last : seg.getLast? = some (mixSite x y (k' + 1)) := by
        simp only [seg, List.getLast?_map, coords,
          greedyAxisCoords_getLast s_max thresh L hL_pos hL_le ht_pos (x j) (y j),
          Option.map_some]
        exact congrArg some (mixSite_update_eq x y hk)
      have hseg_chain : seg.IsChain (isStationStep s_max thresh L) := by
        have hch := greedyAxisCoords_steps s_max thresh L hL_pos hL_le ht_pos (x j) (y j)
        rw [List.isChain_map]
        exact hch.imp fun u v huv => ⟨j, fun i hi => by rw [Function.update_of_ne hi, Function.update_of_ne hi],
          by rwa [Function.update_self, Function.update_self]⟩
      have hgo_ne : go k' ≠ [] := fun he => by rw [he] at hh; simp at hh
      rw [hgo_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.head?_append_of_ne_nil _ hgo_ne]; exact hh
      · cases hst : seg.tail with
        | nil =>
          have hseg_s : seg = [mixSite x y k'] := by
            cases hsg : seg with
            | nil => rw [hsg] at hseg_head; simp at hseg_head
            | cons hd tl =>
              rw [hsg] at hst hseg_head
              simp only [List.tail_cons] at hst; subst hst
              simp only [List.head?_cons, Option.some.injEq] at hseg_head; rw [hseg_head]
          rw [hseg_s] at hseg_last; simp only [List.getLast?_singleton, Option.some.injEq] at hseg_last
          rw [List.append_nil, hl, hseg_last]
        | cons hd tl =>
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil hd tl)]
          cases hsg : seg with
          | nil => rw [hsg] at hseg_head; simp at hseg_head
          | cons s0 stl =>
            rw [hsg, List.tail_cons] at hst
            rw [hsg, hst, List.getLast?_cons_cons] at hseg_last
            exact hseg_last
      · intro z hz
        rcases List.mem_append.mp hz with h1 | h2
        · exact hb z h1
        · have hmem := List.mem_of_mem_tail h2
          obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hmem
          intro i
          by_cases hi : i = j
          · subst hi; rw [Function.update_self]
            exact greedyAxisCoords_mem_between s_max thresh L hL_pos hL_le ht_pos (x j) (y j) c hc_mem
          · rw [Function.update_of_ne hi]; dsimp only [mixSite]
            split_ifs
            · exact ⟨min_le_right _ _, le_max_right _ _⟩
            · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact list_isChain_append_tail hc hseg_chain hl hseg_head
      · rw [List.length_append]
        have htl_le : seg.tail.length ≤ coords.length := by
          simp only [List.length_tail, seg, List.length_map]; omega
        have hfilt : Finset.univ.filter (fun i : Fin d => i.val < k' + 1) =
            insert j (Finset.univ.filter (fun i : Fin d => i.val < k')) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; by_cases he : i.val = k'
            · exact Or.inl (Fin.ext he)
            · exact Or.inr (by omega)
          · rintro (rfl | h)
            · exact Nat.lt_succ_self k'
            · exact Nat.lt_succ_of_lt h
        have hj_not : j ∉ Finset.univ.filter (fun i : Fin d => i.val < k') := by
          simp [j]
        rw [hfilt, Finset.sum_insert hj_not]
        have hlen_c : (greedyAxisCoords s_max thresh L hL_pos hL_le ht_pos (x j) (y j)).length = coords.length := rfl
        rw [hlen_c]; omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := hgo d le_rfl
  rw [mixSite_full] at h2
  have hall : Finset.univ.filter (fun j : Fin d => j.val < d) = Finset.univ := by
    ext j; simp [j.isLt]
  rw [hall] at h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### 2. Union bound over a chain of good events -/

/-- If `f` connects two vertices `u, v` whenever `good` holds on every element of a list,
and `u ↔ v` whenever a chain of consecutive pairs holds, we use this simple chain-transitivity helper. -/
private lemma isChain_trans_of_list {α : Type*} {R : α → α → Prop} {E : α → α → Prop}
    (hE_refl : ∀ x, E x x) (hE_trans : ∀ x y z, E x y → E y z → E x z)
    {l : List α} {a b : α} (hch : l.IsChain R) (hh : l.head? = some a) (hl : l.getLast? = some b)
    (hstep : ∀ u v, R u v → E u v) : E a b := by
  induction l generalizing a with
  | nil => simp at hh
  | cons hd tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    cases tl with
    | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; exact hE_refl _
    | cons hd2 tl2 =>
      rw [List.getLast?_cons_cons] at hl
      have ⟨h1, h2⟩ := List.isChain_cons_cons.mp hch
      exact hE_trans _ hd2 _ (hstep _ _ h1) (ih h2 rfl hl)

/-- Simple union bound for `¬ ∀ i ∈ s, P i` over a finite set `s`. -/
private lemma fkEventProb_exists_not_le {V E ι : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q)
    (s : Finset ι) (P : ι → Config E → Prop) :
    G.fkEventProb ξ p q (fun ω => ∃ i ∈ s, ¬ P i ω) ≤
    ∑ i ∈ s, G.fkEventProb ξ p q (fun ω => ¬ P i ω) := by
  classical
  unfold fkEventProb; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hnn := G.fkProb_nonneg ξ hp0 hp1 hq0 ω
  by_cases h : ∃ i ∈ s, ¬ P i ω
  · dsimp only; rw [ite_eq_left h]
    obtain ⟨i, hi, hni⟩ := h
    have hsum : G.fkProb ξ p q ω ≤ ∑ j ∈ s, if ¬ P j ω then G.fkProb ξ p q ω else 0 :=
      (ite_eq_left hni).symm.trans_le (Finset.single_le_sum (f := fun j => if ¬ P j ω then G.fkProb ξ p q ω else 0)
        (fun j _ => by by_cases hj : ¬ P j ω <;> simp [hj, hnn]) hi)
    exact hsum.trans_eq (Finset.sum_congr rfl fun j _ => by congr 1)
  · dsimp only; rw [ite_eq_right h]
    exact Finset.sum_nonneg fun j _ => by by_cases hj : ¬ P j ω <;> simp [hj, hnn]

/-- Union bound over a list of bad events. -/
private lemma fkEventProb_list_union_le {V E α : Type*} [Fintype V] [Fintype E]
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

/-- List of consecutive pairs `(a, b)` in a list. -/
private def adjPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: adjPairs (b :: t)

private lemma adjPairs_length_le {α : Type*} (l : List α) : (adjPairs l).length ≤ l.length := by
  induction l with
  | nil => simp [adjPairs]
  | cons a t ih =>
    cases t with
    | nil => simp [adjPairs]
    | cons b t' => simp [adjPairs]; omega

private lemma adjPairs_forall_of_isChain {α : Type*} {R : α → α → Prop} {l : List α}
    (hch : l.IsChain R) : ∀ p ∈ adjPairs l, R p.1 p.2 := by
  induction l with
  | nil => simp [adjPairs]
  | cons a t ih =>
    cases t with
    | nil => simp [adjPairs]
    | cons b t' =>
      have ⟨h1, h2⟩ := List.isChain_cons_cons.mp hch
      intro p hp; rcases List.mem_cons.mp hp with rfl | htl
      · exact h1
      · exact ih h2 p htl

private lemma isChain_of_forall_adjPairs {α : Type*} {R : α → α → Prop} {l : List α}
    (hall : ∀ p ∈ adjPairs l, R p.1 p.2) : l.IsChain R := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton a
    | cons b t' =>
      exact List.isChain_cons_cons.mpr ⟨hall (a, b) (by simp [adjPairs]),
        ih fun p hp => hall p (by simp [adjPairs, hp])⟩

/-! ### 3. Main §3 Theorem: `lemma_links` -/

/-- Transfer `hBox` from wired `B_{M+S}` to free `B_{M+S}` (and hence to any `(Λ, ξ)` containing
`z + B_{M+S}` by `region_free_le_region_prob` and translation!). -/
lemma wired_box_arm_transfer_free {d m M S : ℕ} (hd : 0 < d) (hmM : m ≤ M) (hS : 1 ≤ S)
    {p' q : ℝ} (hp0 : 0 < p') (hp1 : p' < 1) (hq : 1 ≤ q) :
    1 - (regionGraph (Box d (M + S))).fkEventProb freePartition p' q
      (hasBallArmAt (0 : Site d) m M (by
        intro w hw; rw [mem_translateRegion_iff] at hw
        exact Box_subset_Box_lat (Nat.le_add_right M S) (by simpa using hw))) ≤
    hBox d m (M + S) p' q + ((inducedEdges (Box d M)).card : ℝ) * disc hd S p' q := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hsub_M : translateRegion (0 : Site d) (Box d M) ⊆ Box d (M + S) := by
    intro w hw; rw [mem_translateRegion_iff] at hw
    exact Box_subset_Box_lat (Nat.le_add_right M S) (by simpa using hw)
  have hmem0 : ∀ w : Site d, w ∈ translateRegion (0 : Site d) (Box d M) ↔ w ∈ Box d M :=
    fun w => by rw [mem_translateRegion_iff, sub_zero]
  let A_loc : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d M)} → Prop :=
    fun ω => ∃ x : {w : Site d // w ∈ Box d M}, x.1 ∈ Box d m ∧
      ∃ y : {w : Site d // w ∈ Box d M}, y.1 ∈ innerBoundary (Box d M) ∧
        (regionGraph (Box d M)).connRel freePartition ω x y
  have hcmp := fk_region_any_event_diff_free hd hS (Finset.Subset.refl (Box d (M + S)))
    (wiredPartition (Box d (M + S)))
    (fun u v hr => by
      rcases hr with rfl | ⟨hu, hv⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl ⟨hu, hv⟩)))
    hp0 hp1 hq A_loc
  have hdiff : (regionGraph (Box d (M + S))).fkEventProb (wiredPartition (Box d (M + S))) p' q
        (fun ω => A_loc (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω)) -
      (regionGraph (Box d (M + S))).fkEventProb freePartition p' q
        (fun ω => A_loc (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω)) ≤
      ((inducedEdges (Box d M)).card : ℝ) * disc hd S p' q :=
    (abs_le.mp hcmp).2
  have hw_le : wiredBoxArmProb d m (M + S) p' q ≤
      (regionGraph (Box d (M + S))).fkEventProb (wiredPartition (Box d (M + S))) p' q
        (fun ω => A_loc (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω)) := by
    unfold wiredBoxArmProb; rw [dif_pos (by omega : m ≤ M + S)]
    unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : boxArmEvent (d := d) (by omega : m ≤ M + S) ω
    · have hA : A_loc (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω) := by
        obtain ⟨x, hxm, y, hyb, hcr⟩ := h
        have hxM : x.1 ∈ Box d M := Box_subset_Box_lat hmM hxm
        have hres := arm_restrict_to_subbox (Box_subset_Box_lat (Nat.le_add_right M S)) hxM
          (fun w hw hwb => by
            rw [mem_innerBoundary_Box_iff] at hwb ⊢
            refine ⟨hw, ?_⟩
            obtain ⟨_, j, hj | hj⟩ := hwb
            · have h1 := (mem_Box_iff.mp hw j).2; exact ⟨j, Or.inl (by omega)⟩
            · have h1 := (mem_Box_iff.mp hw j).1; exact ⟨j, Or.inr (by omega)⟩)
          ω ⟨y, hyb, hcr⟩
        exact ⟨⟨x.1, hxM⟩, hxm, hres⟩
      rw [ite_eq_left h, ite_eq_left hA]
    · rw [ite_eq_right h]; split_ifs
      · exact (regionGraph (Box d (M + S))).fkProb_nonneg _ hp0.le hp1.le hq0 ω
      · exact le_rfl
  have hA_eq : (regionGraph (Box d (M + S))).fkEventProb freePartition p' q
        (fun ω => A_loc (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω)) =
      (regionGraph (Box d (M + S))).fkEventProb freePartition p' q
        (hasBallArmAt (0 : Site d) m M hsub_M) := by
    unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
    have hiff : A_loc (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω) ↔
        hasBallArmAt (0 : Site d) m M hsub_M ω := by
      constructor
      · rintro ⟨x, hxm, y, hyb, hcr⟩
        have hfwd : ∀ u v : {w : Site d // w ∈ Box d M},
            (regionGraph (Box d M)).connRel freePartition
              (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω) u v →
            (regionGraph (translateRegion (0 : Site d) (Box d M))).connRel freePartition
              (resRegionCfg hsub_M ω) ⟨u.1, (hmem0 _).mpr u.2⟩ ⟨v.1, (hmem0 _).mpr v.2⟩ := by
          intro u v h; induction h with
          | rel u v huv =>
            rcases huv with rfl | ⟨e, he, hend⟩
            · exact Relation.EqvGen.refl _
            · have he0 : e.1 ∈ inducedEdges (translateRegion (0 : Site d) (Box d M)) := by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hmem0 _).mpr h1', h2'⟩, (hmem0 _).mpr hd'⟩
              refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he0⟩, he, ?_⟩)
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext (congrArg (fun t : {w : Site d // w ∈ Box d M} => t.1) h1),
                              Subtype.ext (congrArg (fun t : {w : Site d // w ∈ Box d M} => t.1) h2)⟩
              · exact Or.inr ⟨Subtype.ext (congrArg (fun t : {w : Site d // w ∈ Box d M} => t.1) h1),
                              Subtype.ext (congrArg (fun t : {w : Site d // w ∈ Box d M} => t.1) h2)⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
        exact ⟨x.1, mem_translateRegion_iff.mpr (by simpa using hxm), (hmem0 _).mpr x.2,
          ⟨y.1, (hmem0 _).mpr y.2⟩,
          by rw [innerBoundary_translateRegion, mem_translateRegion_iff]; simpa using hyb,
          hfwd x y hcr⟩
      · rintro ⟨u, hum, huM, y, hyb, hcr⟩
        have hbwd : ∀ a b : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)},
            (regionGraph (translateRegion (0 : Site d) (Box d M))).connRel freePartition
              (resRegionCfg hsub_M ω) a b →
            (regionGraph (Box d M)).connRel freePartition
              (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω)
              ⟨a.1, (hmem0 _).mp a.2⟩ ⟨b.1, (hmem0 _).mp b.2⟩ := by
          intro a b h; induction h with
          | rel a b hab =>
            rcases hab with rfl | ⟨e, he, hend⟩
            · exact Relation.EqvGen.refl _
            · have he0 : e.1 ∈ inducedEdges (Box d M) := by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hmem0 _).mp h1', h2'⟩, (hmem0 _).mp hd'⟩
              refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he0⟩, he, ?_⟩)
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext (congrArg (fun t : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)} => t.1) h1),
                              Subtype.ext (congrArg (fun t : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)} => t.1) h2)⟩
              · exact Or.inr ⟨Subtype.ext (congrArg (fun t : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)} => t.1) h1),
                              Subtype.ext (congrArg (fun t : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)} => t.1) h2)⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
        exact ⟨⟨u, (hmem0 _).mp huM⟩, by rw [mem_translateRegion_iff, sub_zero] at hum; exact hum,
          ⟨y.1, (hmem0 _).mp y.2⟩,
          by rw [innerBoundary_translateRegion, mem_translateRegion_iff, sub_zero] at hyb; exact hyb,
          hbwd ⟨u, huM⟩ y hcr⟩
    dsimp only
    by_cases h : A_loc (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  unfold hBox; linarith [hdiff, hw_le, hA_eq]

/-- Free-law `M`-arm lower bound at `p_+` (via `p' < p_+` comparison with wired `B_{M+S}`):
`φ^0_{B_{M+S}, p_+, q}(0 ↔ ∂B_M) ≥ θ(p') - |E(B_M)| * disc hd S p' q`. -/
lemma free_origin_arm_ge_theta_sub_disc {d M S : ℕ} (hd : 0 < d) (hS : 1 ≤ S)
    {p' p_plus q : ℝ} (hp'0 : 0 < p') (hle : p' ≤ p_plus) (hp1 : p_plus < 1) (hq : 1 ≤ q) :
    theta d p' q - ((inducedEdges (Box d M)).card : ℝ) * disc hd S p' q ≤
    (regionGraph (Box d (M + S))).fkEventProb freePartition p_plus q
      (hasArmAt (0 : Site d) (0 : Site d) M (by
        intro w hw; rw [mem_translateRegion_iff] at hw
        exact Box_subset_Box_lat (Nat.le_add_right M S) (by simpa using hw))) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hp'1 : p' < 1 := lt_of_le_of_lt hle hp1
  have hsub_M : translateRegion (0 : Site d) (Box d M) ⊆ Box d (M + S) := by
    intro w hw; rw [mem_translateRegion_iff] at hw
    exact Box_subset_Box_lat (Nat.le_add_right M S) (by simpa using hw)
  have hmem0 : ∀ w : Site d, w ∈ translateRegion (0 : Site d) (Box d M) ↔ w ∈ Box d M :=
    fun w => by rw [mem_translateRegion_iff, sub_zero]
  let A_loc : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d M)} → Prop :=
    fun ω => ∃ y : {w : Site d // w ∈ Box d M}, y.1 ∈ innerBoundary (Box d M) ∧
      (regionGraph (Box d M)).connRel freePartition ω ⟨0, zero_mem_Box d M⟩ y
  have hcmp := fk_region_any_event_diff_free hd hS (Finset.Subset.refl (Box d (M + S)))
    (wiredPartition (Box d (M + S)))
    (fun u v hr => by rcases hr with rfl | ⟨hu, hv⟩; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl ⟨hu, hv⟩)))
    hp'0 hp'1 hq A_loc
  have hdiff : (regionGraph (Box d (M + S))).fkEventProb (wiredPartition (Box d (M + S))) p' q
        (fun ω => A_loc (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω)) -
      (regionGraph (Box d (M + S))).fkEventProb freePartition p' q
        (fun ω => A_loc (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω)) ≤
      ((inducedEdges (Box d M)).card : ℝ) * disc hd S p' q :=
    (abs_le.mp hcmp).2
  have hθ_le : theta d p' q ≤
      (regionGraph (Box d (M + S))).fkEventProb (wiredPartition (Box d (M + S))) p' q
        (fun ω => A_loc (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω)) := by
    refine (theta_le_wiredArmProb d (M + S) hp'0.le hp'1.le hq).trans ?_
    unfold wiredArmProb fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : ∃ y : {w : Site d // w ∈ Box d (M + S)}, y.1 ∈ innerBoundary (Box d (M + S)) ∧
        (regionGraph (Box d (M + S))).connRel freePartition ω ⟨0, zero_mem_Box d (M + S)⟩ y
    · have hres := arm_restrict_to_subbox (Box_subset_Box_lat (Nat.le_add_right M S))
        (zero_mem_Box d M)
        (fun w hw hwb => by
          rw [mem_innerBoundary_Box_iff] at hwb ⊢; refine ⟨hw, ?_⟩
          obtain ⟨_, j, hj | hj⟩ := hwb
          · have := (mem_Box_iff.mp hw j).2; exact ⟨j, Or.inl (by omega)⟩
          · have := (mem_Box_iff.mp hw j).1; exact ⟨j, Or.inr (by omega)⟩)
        ω h
      rw [ite_eq_left h]; split_ifs with hres'
      · exact le_rfl
      · exact (hres' hres).elim
    · rw [ite_eq_right h]; split_ifs
      · exact (regionGraph (Box d (M + S))).fkProb_nonneg _ hp'0.le hp'1.le hq0 ω
      · exact le_rfl
  have hmono_p : (regionGraph (Box d (M + S))).fkEventProb freePartition p' q
        (fun ω => A_loc (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω)) ≤
      (regionGraph (Box d (M + S))).fkEventProb freePartition p_plus q
        (fun ω => A_loc (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω)) :=
    fkEventProb_mono_p' _ freePartition hp'0.le hle hp1.le hq
      (A := fun ω => A_loc (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω))
      (fun ω₁ ω₂ hle' ⟨y, hyb, hcr⟩ => ⟨y, hyb, connRel_mono_cfg _ freePartition (fun e => hle' _) hcr⟩)
  have hA_eq : (regionGraph (Box d (M + S))).fkEventProb freePartition p_plus q
        (fun ω => A_loc (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω)) =
      (regionGraph (Box d (M + S))).fkEventProb freePartition p_plus q
        (hasArmAt (0 : Site d) (0 : Site d) M hsub_M) := by
    unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
    have hiff : A_loc (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω) ↔
        hasArmAt (0 : Site d) (0 : Site d) M hsub_M ω := by
      constructor
      · rintro ⟨y, hyb, hcr⟩
        have hfwd : ∀ u v : {w : Site d // w ∈ Box d M},
            (regionGraph (Box d M)).connRel freePartition
              (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω) u v →
            (regionGraph (translateRegion (0 : Site d) (Box d M))).connRel freePartition
              (resRegionCfg hsub_M ω) ⟨u.1, (hmem0 _).mpr u.2⟩ ⟨v.1, (hmem0 _).mpr v.2⟩ := by
          intro u v h; induction h with
          | rel u v huv =>
            rcases huv with rfl | ⟨e, he, hend⟩
            · exact Relation.EqvGen.refl _
            · have he0 : e.1 ∈ inducedEdges (translateRegion (0 : Site d) (Box d M)) := by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hmem0 _).mpr h1', h2'⟩, (hmem0 _).mpr hd'⟩
              refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he0⟩, he, ?_⟩)
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext (congrArg (fun t : {w : Site d // w ∈ Box d M} => t.1) h1),
                              Subtype.ext (congrArg (fun t : {w : Site d // w ∈ Box d M} => t.1) h2)⟩
              · exact Or.inr ⟨Subtype.ext (congrArg (fun t : {w : Site d // w ∈ Box d M} => t.1) h1),
                              Subtype.ext (congrArg (fun t : {w : Site d // w ∈ Box d M} => t.1) h2)⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
        exact ⟨(hmem0 _).mpr (zero_mem_Box d M), ⟨y.1, (hmem0 _).mpr y.2⟩,
          by rw [innerBoundary_translateRegion, mem_translateRegion_iff]; simpa using hyb,
          hfwd ⟨0, zero_mem_Box d M⟩ y hcr⟩
      · rintro ⟨_, y, hyb, hcr⟩
        have hbwd : ∀ a b : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)},
            (regionGraph (translateRegion (0 : Site d) (Box d M))).connRel freePartition
              (resRegionCfg hsub_M ω) a b →
            (regionGraph (Box d M)).connRel freePartition
              (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω)
              ⟨a.1, (hmem0 _).mp a.2⟩ ⟨b.1, (hmem0 _).mp b.2⟩ := by
          intro a b h; induction h with
          | rel a b hab =>
            rcases hab with rfl | ⟨e, he, hend⟩
            · exact Relation.EqvGen.refl _
            · have he0 : e.1 ∈ inducedEdges (Box d M) := by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hmem0 _).mp h1', h2'⟩, (hmem0 _).mp hd'⟩
              refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he0⟩, he, ?_⟩)
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext (congrArg (fun t : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)} => t.1) h1),
                              Subtype.ext (congrArg (fun t : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)} => t.1) h2)⟩
              · exact Or.inr ⟨Subtype.ext (congrArg (fun t : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)} => t.1) h1),
                              Subtype.ext (congrArg (fun t : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)} => t.1) h2)⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
        exact ⟨⟨y.1, (hmem0 _).mp y.2⟩,
          by rw [innerBoundary_translateRegion, mem_translateRegion_iff, sub_zero] at hyb; exact hyb,
          hbwd _ y hcr⟩
    dsimp only
    by_cases h : A_loc (resRegionCfg (Box_subset_Box_lat (Nat.le_add_right M S)) ω)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  linarith [hdiff, hθ_le, hmono_p, hA_eq]

/-- Translation helper for `region_free_le_region_prob` on `hasBallArmAt z m M` from `Box d (M+S)`. -/
lemma fk_ball_arm_translate_lower {d m M S : ℕ} {z : Site d} {Λ : Finset (Site d)}
    (hsub : translateRegion z (Box d (M + S)) ⊆ Λ)
    (ξ : Setoid {x : Site d // x ∈ Λ}) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    let hsub_0 : translateRegion (0 : Site d) (Box d M) ⊆ Box d (M + S) := by
      intro w hw; rw [mem_translateRegion_iff] at hw
      exact Box_subset_Box_lat (Nat.le_add_right M S) (by simpa using hw)
    let hsub_z : translateRegion z (Box d M) ⊆ Λ := fun w hw => by
      rw [mem_translateRegion_iff] at hw
      exact hsub (mem_translateRegion_iff.mpr (Box_subset_Box_lat (Nat.le_add_right M S) hw))
    (regionGraph (Box d (M + S))).fkEventProb freePartition p q
      (hasBallArmAt (0 : Site d) m M hsub_0) ≤
    (regionGraph Λ).fkEventProb ξ p q (hasBallArmAt z m M hsub_z) := by
  classical
  intro hsub_0 hsub_z
  let Bz := translateRegion z (Box d (M + S))
  have hsub_z' : translateRegion z (Box d M) ⊆ Bz := fun w hw => by
    rw [mem_translateRegion_iff] at hw ⊢; exact Box_subset_Box_lat (Nat.le_add_right M S) hw
  have h1 := region_free_le_region_prob hsub ξ hp0 hp1 hq
    (hasBallArmAt z m M hsub_z') (hasBallArmAt_inc z m M hsub_z')
  have htr : (regionGraph (Box d (M + S))).fkEventProb freePartition p q
        (hasBallArmAt (0 : Site d) m M hsub_0) =
      (regionGraph Bz).fkEventProb freePartition p q (hasBallArmAt z m M hsub_z') := by
    let iso := regionTranslateIso z (Box d (M + S)) false
    have htr' := iso.fkEventProb_eq p q (hasBallArmAt z m M hsub_z')
    simp only [Bool.false_eq_true, ↓reduceIte] at htr'
    rw [htr']; unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
    have hconn_tr : ∀ a b : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)},
        (regionGraph (translateRegion (0 : Site d) (Box d M))).connRel freePartition (resRegionCfg hsub_0 ω) a b ↔
        (regionGraph (translateRegion z (Box d M))).connRel freePartition (resRegionCfg hsub_z' (iso.pushCfg ω))
          ⟨a.1 + z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp a.2)⟩
          ⟨b.1 + z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp b.2)⟩ := by
      intro a b; constructor
      · have hfwd : ∀ x y : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)},
            (regionGraph (translateRegion (0 : Site d) (Box d M))).connRel freePartition (resRegionCfg hsub_0 ω) x y →
            (regionGraph (translateRegion z (Box d M))).connRel freePartition (resRegionCfg hsub_z' (iso.pushCfg ω))
              ⟨x.1 + z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp x.2)⟩
              ⟨y.1 + z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp y.2)⟩ := by
          intro x y h; induction h with
          | rel x y hxy =>
            rcases hxy with rfl | ⟨e, he, hend⟩
            · exact Relation.EqvGen.refl _
            · have hez : (e.1.1 + z, e.1.2) ∈ inducedEdges (translateRegion z (Box d M)) := by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                rcases Finset.mem_product.mp hp' with ⟨h1', _⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp h1'), Finset.mem_univ _⟩, ?_⟩
                have hs : stepPos (e.1.1 + z) e.1.2 = stepPos e.1.1 e.1.2 + z := by
                  funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> simp [hj]; ring
                rw [hs]; exact mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp hd')
              have he_cfg : resRegionCfg hsub_z' (iso.pushCfg ω) ⟨(e.1.1 + z, e.1.2), hez⟩ = true := by
                change ω (iso.edgeEquiv.symm _) = true
                have hez_B : (e.1.1 + z, e.1.2) ∈ inducedEdges Bz := by
                  rcases Finset.mem_filter.mp hez with ⟨hp', hd'⟩
                  rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_z' h1', h2'⟩, hsub_z' hd'⟩
                have he_B : e.1 ∈ inducedEdges (Box d (M + S)) := by
                  rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                  rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_0 h1', h2'⟩, hsub_0 hd'⟩
                have hsy : iso.edgeEquiv.symm ⟨(e.1.1 + z, e.1.2), hez_B⟩ = ⟨e.1, he_B⟩ :=
                  Subtype.ext (Prod.ext (by funext j; change e.1.1 j + z j - z j = e.1.1 j; ring) rfl)
                rw [hsy]; exact he
              refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(e.1.1 + z, e.1.2), hez⟩, he_cfg, ?_⟩)
              have hs : stepPos (e.1.1 + z) e.1.2 = stepPos e.1.1 e.1.2 + z := by
                funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> simp [hj]; ring
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext (by change e.1.1 + z = x.1 + z; exact congrArg (· + z) (congrArg (fun t : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)} => t.1) h1)),
                              Subtype.ext (by change stepPos (e.1.1 + z) e.1.2 = y.1 + z; rw [hs]; exact congrArg (· + z) (congrArg (fun t : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)} => t.1) h2))⟩
              · exact Or.inr ⟨Subtype.ext (by change e.1.1 + z = y.1 + z; exact congrArg (· + z) (congrArg (fun t : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)} => t.1) h1)),
                              Subtype.ext (by change stepPos (e.1.1 + z) e.1.2 = x.1 + z; rw [hs]; exact congrArg (· + z) (congrArg (fun t : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)} => t.1) h2))⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
        exact hfwd a b
      · have hbwd : ∀ x y : {w : Site d // w ∈ translateRegion z (Box d M)},
            (regionGraph (translateRegion z (Box d M))).connRel freePartition (resRegionCfg hsub_z' (iso.pushCfg ω)) x y →
            (regionGraph (translateRegion (0 : Site d) (Box d M))).connRel freePartition (resRegionCfg hsub_0 ω)
              ⟨x.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp x.2)⟩
              ⟨y.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp y.2)⟩ := by
          intro x y h; induction h with
          | rel x y hxy =>
            rcases hxy with rfl | ⟨e, he, hend⟩
            · exact Relation.EqvGen.refl _
            · have he0 : (e.1.1 - z, e.1.2) ∈ inducedEdges (translateRegion (0 : Site d) (Box d M)) := by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                rcases Finset.mem_product.mp hp' with ⟨h1', _⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp h1'), Finset.mem_univ _⟩, ?_⟩
                have hs : stepPos (e.1.1 - z) e.1.2 = stepPos e.1.1 e.1.2 - z := by
                  funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> simp [hj]; ring
                rw [hs]; exact mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp hd')
              have he_cfg : resRegionCfg hsub_0 ω ⟨(e.1.1 - z, e.1.2), he0⟩ = true := by
                change ω (iso.edgeEquiv.symm _) = true at he
                have hsy : iso.edgeEquiv.symm ⟨e.1, by
                  rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                  rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_z' h1', h2'⟩, hsub_z' hd'⟩⟩ =
                  ⟨(e.1.1 - z, e.1.2), by
                    rcases Finset.mem_filter.mp he0 with ⟨hp', hd'⟩
                    rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_0 h1', h2'⟩, hsub_0 hd'⟩⟩ :=
                  Subtype.ext (Prod.ext (by funext j; change e.1.1 j - z j = e.1.1 j - z j; rfl) rfl)
                rw [hsy] at he; exact he
              refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(e.1.1 - z, e.1.2), he0⟩, he_cfg, ?_⟩)
              have hs : stepPos (e.1.1 - z) e.1.2 = stepPos e.1.1 e.1.2 - z := by
                funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> simp [hj]; ring
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext (by change e.1.1 - z = x.1 - z; exact congrArg (· - z) (congrArg (fun t : {w : Site d // w ∈ translateRegion z (Box d M)} => t.1) h1)),
                              Subtype.ext (by change stepPos (e.1.1 - z) e.1.2 = y.1 - z; rw [hs]; exact congrArg (· - z) (congrArg (fun t : {w : Site d // w ∈ translateRegion z (Box d M)} => t.1) h2))⟩
              · exact Or.inr ⟨Subtype.ext (by change e.1.1 - z = y.1 - z; exact congrArg (· - z) (congrArg (fun t : {w : Site d // w ∈ translateRegion z (Box d M)} => t.1) h1)),
                              Subtype.ext (by change stepPos (e.1.1 - z) e.1.2 = x.1 - z; rw [hs]; exact congrArg (· - z) (congrArg (fun t : {w : Site d // w ∈ translateRegion z (Box d M)} => t.1) h2))⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
        intro h
        have h' := hbwd _ _ h
        have ha : (⟨a.1 + z - z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp a.2)⟩ :
            {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)}) = a := Subtype.ext (add_sub_cancel_right a.1 z)
        have hb : (⟨b.1 + z - z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp b.2)⟩ :
            {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)}) = b := Subtype.ext (add_sub_cancel_right b.1 z)
        rwa [ha, hb] at h'
    have hiff : hasBallArmAt (0 : Site d) m M hsub_0 ω ↔
        hasBallArmAt z m M hsub_z' (iso.pushCfg ω) := by
      constructor
      · rintro ⟨u, hum, huM, y, hyb, hcr⟩
        refine ⟨u + z,
          mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp hum),
          mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp huM),
          ⟨y.1 + z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp y.2)⟩,
          by rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hyb ⊢; rw [add_sub_cancel_right]; simpa using hyb,
          (hconn_tr ⟨u, huM⟩ y).mp hcr⟩
      · rintro ⟨u, hum, huM, y, hyb, hcr⟩
        let u0 : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)} :=
          ⟨u - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp huM)⟩
        let y0 : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d M)} :=
          ⟨y.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp y.2)⟩
        have hu_eq : (⟨u0.1 + z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp u0.2)⟩ :
            {w : Site d // w ∈ translateRegion z (Box d M)}) = ⟨u, huM⟩ := Subtype.ext (sub_add_cancel u z)
        have hy_eq : (⟨y0.1 + z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp y0.2)⟩ :
            {w : Site d // w ∈ translateRegion z (Box d M)}) = y := Subtype.ext (sub_add_cancel y.1 z)
        refine ⟨u - z,
          mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp hum),
          u0.2, y0,
          by rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hyb ⊢; simpa using hyb,
          (hconn_tr u0 y0).mpr (by rwa [hu_eq, hy_eq])⟩
    dsimp only
    by_cases h : hasBallArmAt (0 : Site d) m M hsub_0 ω
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  exact htr.trans_le (h1.trans_eq (by
    unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
    have : hasBallArmAt z m M hsub_z' (resRegionCfg hsub ω) ↔ hasBallArmAt z m M hsub_z ω := Iff.rfl
    simp [this]))

end FkSlab
