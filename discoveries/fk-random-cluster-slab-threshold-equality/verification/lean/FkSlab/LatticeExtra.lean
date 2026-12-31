import FkSlab.Lattice

/-!
# Lattice Extras: Right-Continuity of `theta`, Finite-Volume Density (Chebyshev), and Torus

This module completes the §1 preliminaries of `proof.tex`:
1. `wiredArmProb_anti_n`, `wiredArmProb_mono_p`, `wiredArmProb_continuousOn`,
   `theta_mono_p`, `theta_right_continuous`, and `exists_compact_gap_interval`.
2. **Finite-volume Chebyshev density bound** (`wired_box_density_chebyshev`), which replaces
   Birkhoff's ergodic theorem in Case 1 (§4) and §5.2 with an elementary covariance bound on
   distant boxes under `φ^1_{B_N, p, q}`.
3. **Periodic torus graph** `torusGraph d M` with exact translation invariance (`torusShiftIso`)
   and box comparison bounds for the proof of `h_k(p) ≤ C k^{-c}` in `LocalLattice`.
-/

namespace FkSlab

open FinGraph

/-! ### 1. Monotonicity, Continuity, and Right-Continuity of `theta` -/

lemma Box_subset_Box_lat {d n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : Box d n₁ ⊆ Box d n₂ := by
  intro x hx; rw [mem_Box_iff] at hx ⊢
  intro i; have := hx i; exact ⟨by omega, by omega⟩

lemma wiredArmProb_nonneg (d n : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q) :
    0 ≤ wiredArmProb d n p q :=
  (regionGraph (Box d n)).fkEventProb_nonneg (wiredPartition (Box d n)) hp0 hp1 (lt_of_lt_of_le one_pos hq) _

lemma wiredArmProb_le_one (d n : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q) :
    wiredArmProb d n p q ≤ 1 :=
  (regionGraph (Box d n)).fkEventProb_le_one (wiredPartition (Box d n)) hp0 hp1 (lt_of_lt_of_le one_pos hq) _

lemma theta_nonneg (d : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q) :
    0 ≤ theta d p q := by
  unfold theta
  exact le_csInf ⟨wiredArmProb d 0 p q, 0, rfl⟩ fun _ ⟨n, hn⟩ => hn ▸ wiredArmProb_nonneg d n hp0 hp1 hq

lemma theta_le_wiredArmProb (d n : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q) :
    theta d p q ≤ wiredArmProb d n p q :=
  csInf_le ⟨0, fun _ ⟨m, hm⟩ => hm ▸ wiredArmProb_nonneg d m hp0 hp1 hq⟩ ⟨n, rfl⟩

lemma theta_le_one (d : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q) :
    theta d p q ≤ 1 :=
  (theta_le_wiredArmProb d 0 hp0 hp1 hq).trans (wiredArmProb_le_one d 0 hp0 hp1 hq)

lemma wiredArmProb_mono_p (d n : ℕ) {p₁ p₂ q : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp : p₁ ≤ p₂) (hp₂1 : p₂ ≤ 1) (hq : 1 ≤ q) :
    wiredArmProb d n p₁ q ≤ wiredArmProb d n p₂ q := by
  refine (regionGraph (Box d n)).fkEventProb_mono_param le_rfl hp₁0 hp hp₂1 hq ?_
  rintro ω₁ ω₂ hle ⟨y, hyb, hr⟩
  refine ⟨y, hyb, ?_⟩
  have hmono : ∀ a b, (regionGraph (Box d n)).connRel freePartition ω₁ a b →
      (regionGraph (Box d n)).connRel freePartition ω₂ a b := by
    intro a b h; induction h with
    | rel u v huv => exact Relation.EqvGen.rel u v (huv.elim Or.inl fun ⟨e, he, hend⟩ => Or.inr ⟨e, hle e he, hend⟩)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  exact hmono _ _ hr

lemma theta_mono_p (d : ℕ) {p₁ p₂ q : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp : p₁ ≤ p₂) (hp₂1 : p₂ ≤ 1) (hq : 1 ≤ q) :
    theta d p₁ q ≤ theta d p₂ q := by
  unfold theta
  refine le_csInf ⟨wiredArmProb d 0 p₂ q, 0, rfl⟩ ?_
  rintro _ ⟨n, rfl⟩
  exact (theta_le_wiredArmProb d n hp₁0 (hp.trans hp₂1) hq).trans
    (wiredArmProb_mono_p d n hp₁0 hp hp₂1 hq)

lemma wiredArmProb_continuousOn (d n : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    ContinuousOn (fun p => wiredArmProb d n p q) (Set.Ioo (0 : ℝ) 1) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let f : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d n)} → ℝ :=
    fun ω => if ∃ y : {x : Site d // x ∈ Box d n}, y.1 ∈ innerBoundary (Box d n) ∧
        (regionGraph (Box d n)).connRel freePartition ω ⟨0, zero_mem_Box d n⟩ y then 1 else 0
  have heq : ∀ p, wiredArmProb d n p q =
      (regionGraph (Box d n)).fkExpect (wiredPartition (Box d n)) p q f := fun p => by
    unfold wiredArmProb fkEventProb fkExpect
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [f]
    by_cases h : ∃ y : {x : Site d // x ∈ Box d n}, y.1 ∈ innerBoundary (Box d n) ∧
        (regionGraph (Box d n)).connRel freePartition ω ⟨0, zero_mem_Box d n⟩ y
    · rw [show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from if_pos h, if_pos h, mul_one]
    · rw [show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from if_neg h, if_neg h, mul_zero]
  simp_rw [heq]
  exact (regionGraph (Box d n)).continuousOn_fkExpect (wiredPartition (Box d n)) hq0 f

/-- **Right-continuity of `theta`**: since `theta` is nondecreasing and the infimum of continuous
functions `wiredArmProb d n · q`, for any `p₀ ∈ (0, 1)` and `ε > 0` there is `p₁ ∈ (p₀, 1)` with
`theta d p₁ q ≤ theta d p₀ q + ε`. -/
theorem theta_right_continuous (d : ℕ) {p₀ q ε : ℝ}
    (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hq : 1 ≤ q) (hε : 0 < ε) :
    ∃ p₁ : ℝ, p₀ < p₁ ∧ p₁ < 1 ∧ theta d p₁ q ≤ theta d p₀ q + ε := by
  have hlt : theta d p₀ q < theta d p₀ q + ε / 2 := by linarith
  obtain ⟨r, ⟨n, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
    (s := {r : ℝ | ∃ n : ℕ, r = wiredArmProb d n p₀ q})
    ⟨wiredArmProb d 0 p₀ q, 0, rfl⟩ hlt
  have hcont := (wiredArmProb_continuousOn d n hq).continuousAt
    (Ioo_mem_nhds hp₀0 hp₀1)
  have hmem := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
  obtain ⟨δ, hδ, hdist⟩ := hmem
  let p₁ := min (p₀ + δ / 2) ((p₀ + 1) / 2)
  have hp₁_gt : p₀ < p₁ := lt_min (by linarith) (by linarith)
  have hp₁_lt : p₁ < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hd : dist p₁ p₀ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hp₁_gt)]
    have := min_le_left (p₀ + δ / 2) ((p₀ + 1) / 2)
    linarith
  have hw := hdist hd
  rw [Real.dist_eq] at hw
  have hw_ub : wiredArmProb d n p₁ q < wiredArmProb d n p₀ q + ε / 2 := by
    linarith [(abs_lt.mp hw).2]
  exact ⟨p₁, hp₁_gt, hp₁_lt,
    (theta_le_wiredArmProb d n (hp₀0.trans hp₁_gt).le hp₁_lt.le hq).trans (by linarith)⟩

lemma wiredArmProb_one {d : ℕ} (hd : 0 < d) (n : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    1 ≤ wiredArmProb d n 1 q := by
  have hw : ∀ ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d n)},
      (regionGraph (Box d n)).fkWeight (wiredPartition (Box d n)) 1 q ω =
      if ω = (fun _ => true) then q ^ (regionGraph (Box d n)).compCount (wiredPartition (Box d n)) (fun _ => true) else 0 := by
    intro ω; unfold fkWeight
    by_cases h : ω = (fun _ => true)
    · subst h; simp [closedCount]
    · have hex : ∃ e, ω e = false := by
        by_contra hall; push_neg at hall; apply h; funext e; cases he : ω e <;> simp_all
      obtain ⟨e, he⟩ := hex
      have hpos : 0 < closedCount ω := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      simp [h, zero_pow hpos.ne']
  let ax : Fin d := ⟨0, hd⟩
  have hwalk : ∀ (k : ℕ), k ≤ n →
      ∃ hk : Function.update (0 : Site d) ax (k : ℤ) ∈ Box d n,
        (regionGraph (Box d n)).connRel freePartition (fun _ => true)
          ⟨0, zero_mem_Box d n⟩ ⟨Function.update (0 : Site d) ax (k : ℤ), hk⟩ := by
    intro k hk; induction k with
    | zero =>
      have h0 : Function.update (0 : Site d) ax ((0 : ℕ) : ℤ) = 0 := by
        funext j; by_cases h : j = ax <;> simp [h]
      have hm : Function.update (0 : Site d) ax ((0 : ℕ) : ℤ) ∈ Box d n := by rw [h0]; exact zero_mem_Box d n
      exact ⟨hm, by
        have : (⟨Function.update (0 : Site d) ax ((0 : ℕ) : ℤ), hm⟩ : {x // x ∈ Box d n}) = ⟨0, zero_mem_Box d n⟩ := Subtype.ext h0
        rw [this]; exact Relation.EqvGen.refl _⟩
    | succ k ih =>
      obtain ⟨hk_in, hr⟩ := ih (Nat.le_of_succ_le hk)
      have hk1_in : Function.update (0 : Site d) ax ((k + 1 : ℕ) : ℤ) ∈ Box d n := by
        rw [mem_Box_iff]; intro j; by_cases h : j = ax
        · subst h; simp; omega
        · simp [h]
      have hst : stepPos (Function.update (0 : Site d) ax (k : ℤ)) ax =
          Function.update (0 : Site d) ax ((k + 1 : ℕ) : ℤ) := by
        funext j; dsimp only [stepPos]; by_cases h : j = ax <;> simp [h]
      have he : (Function.update (0 : Site d) ax (k : ℤ), ax) ∈ inducedEdges (Box d n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk_in, Finset.mem_univ _⟩, hst ▸ hk1_in⟩
      exact ⟨hk1_in, Relation.EqvGen.trans _ _ _ hr
        (Relation.EqvGen.rel _ _ (Or.inr ⟨⟨_, he⟩, rfl, Or.inl ⟨Subtype.ext rfl, Subtype.ext hst⟩⟩))⟩
  obtain ⟨hn_in, hrel⟩ := hwalk n le_rfl
  have hbd : Function.update (0 : Site d) ax (n : ℤ) ∈ innerBoundary (Box d n) :=
    mem_innerBoundary_Box_iff.mpr ⟨hn_in, ax, Or.inl (by simp)⟩
  have harm : ∃ y : {x : Site d // x ∈ Box d n}, y.1 ∈ innerBoundary (Box d n) ∧
      (regionGraph (Box d n)).connRel freePartition (fun _ => true) ⟨0, zero_mem_Box d n⟩ y :=
    ⟨⟨_, hn_in⟩, hbd, hrel⟩
  unfold wiredArmProb fkEventProb fkProb fkZ
  simp only [hw, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hqne : q ^ (regionGraph (Box d n)).compCount (wiredPartition (Box d n)) (fun _ => true) ≠ 0 := by positivity
  rw [Finset.sum_eq_single (fun _ => true)]
  · simp [harm, hqne]
  · intro ω _ hne; simp [hne]
  · simp

/-- Whenever `pc d q < phat_c d q` (for `d ≥ 1`), there is a compact nondegenerate interval
`[p_lo, p_hi]` strictly inside `(pc d q, phat_c d q)` with `0 < theta d p_lo q` and
`theta d p_hi q ≤ 1.04 * theta d p_lo q`. -/
theorem exists_compact_gap_interval {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 1 ≤ q)
    (hgap : pc d q < phat_c d q) :
    ∃ p_lo p_hi : ℝ,
      pc d q < p_lo ∧ p_lo < p_hi ∧ p_hi < phat_c d q ∧
      0 < p_lo ∧ p_hi < 1 ∧
      0 < theta d p_lo q ∧ theta d p_hi q ≤ 1.04 * theta d p_lo q := by
  have hth1 : 0 < theta d 1 q := by
    unfold theta
    exact lt_of_lt_of_le one_pos (le_csInf ⟨wiredArmProb d 0 1 q, 0, rfl⟩ fun _ ⟨n, hn⟩ => hn ▸ wiredArmProb_one hd n hq)
  have hpc_nn : 0 ≤ pc d q := le_csInf ⟨1, ⟨zero_le_one, le_rfl⟩, hth1⟩ fun _ hp => hp.1.1
  have hphat_le1 : phat_c d q ≤ 1 := by
    refine csInf_le ⟨0, fun _ hp => hp.1.1⟩ ⟨⟨zero_le_one, le_rfl⟩, 0, ?_⟩
    have hge : ∀ r, (∃ N : ℕ, 1 ≤ N ∧ ∃ x ∈ Slab d 0 N, r = slabFreeConnProb d 0 N 1 q x) → (1 : ℝ) ≤ r := by
      rintro r ⟨N, _, x, hx, rfl⟩
      unfold slabFreeConnProb; rw [dif_pos hx]
      have hw : ∀ ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Slab d 0 N)},
          (regionGraph (Slab d 0 N)).fkWeight freePartition 1 q ω =
          if ω = (fun _ => true) then q ^ (regionGraph (Slab d 0 N)).compCount freePartition (fun _ => true) else 0 := by
        intro ω; unfold fkWeight
        by_cases he : ω = (fun _ => true)
        · subst he; simp [closedCount]
        · have hex : ∃ e, ω e = false := by
            by_contra hall; push_neg at hall; apply he; funext e; cases h' : ω e <;> simp_all
          obtain ⟨e, he'⟩ := hex
          have hpos : 0 < closedCount ω := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩⟩
          simp [he, zero_pow hpos.ne']
      have hconn : (regionGraph (Slab d 0 N)).connRel freePartition (fun _ => true) ⟨0, zero_mem_Slab d 0 N⟩ ⟨x, hx⟩ := by
        have hstep : ∀ (y : Site d) (i : Fin d) (hy : y ∈ Slab d 0 N) (hz : stepPos y i ∈ Slab d 0 N),
            (regionGraph (Slab d 0 N)).connRel freePartition (fun _ => true) ⟨y, hy⟩ ⟨stepPos y i, hz⟩ :=
          fun y i hy hz => Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(y, i),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩, hz⟩⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩)
        have hwalk : ∀ (k : ℕ) (y : Site d) (i : Fin d) (hy : y ∈ Slab d 0 N)
            (hyn : Function.update y i (y i + (k : ℤ)) ∈ Slab d 0 N),
            (∀ j : ℕ, j ≤ k → Function.update y i (y i + (j : ℤ)) ∈ Slab d 0 N) →
            (regionGraph (Slab d 0 N)).connRel freePartition (fun _ => true) ⟨y, hy⟩ ⟨Function.update y i (y i + (k : ℤ)), hyn⟩ := by
          intro k; induction k with
          | zero =>
            intro y i hy hyn _
            have heq : Function.update y i (y i + ((0 : ℕ) : ℤ)) = y := by funext j; by_cases hj : j = i <;> simp [hj]
            have hsub : (⟨Function.update y i (y i + ((0 : ℕ) : ℤ)), hyn⟩ : {z // z ∈ Slab d 0 N}) = ⟨y, hy⟩ := Subtype.ext heq
            rw [hsub]; exact Relation.EqvGen.refl _
          | succ k ih =>
            intro y i hy hyn hall
            have hk_in := hall k (Nat.le_succ k)
            have h1 := ih y i hy hk_in fun j hj => hall j (Nat.le_succ_of_le hj)
            have hst : stepPos (Function.update y i (y i + (k : ℤ))) i = Function.update y i (y i + ((k + 1 : ℕ) : ℤ)) := by
              funext j; dsimp only [stepPos]; by_cases hj : j = i
              · subst hj; simp; ring
              · simp [hj]
            have h2 := hstep _ i hk_in (hst ▸ hyn)
            have heq : (⟨stepPos (Function.update y i (y i + (k : ℤ))) i, hst ▸ hyn⟩ : {z // z ∈ Slab d 0 N}) =
                ⟨Function.update y i (y i + ((k + 1 : ℕ) : ℤ)), hyn⟩ := Subtype.ext hst
            rw [heq] at h2; exact Relation.EqvGen.trans _ _ _ h1 h2
        have haxis : ∀ (y : Site d) (i : Fin d) (hy : y ∈ Slab d 0 N) (t : ℤ) (hyt : Function.update y i t ∈ Slab d 0 N),
            (∀ s : ℤ, min (y i) t ≤ s → s ≤ max (y i) t → Function.update y i s ∈ Slab d 0 N) →
            (regionGraph (Slab d 0 N)).connRel freePartition (fun _ => true) ⟨y, hy⟩ ⟨Function.update y i t, hyt⟩ := by
          intro y i hy t hyt hseg
          by_cases hle : y i ≤ t
          · let k := (t - y i).toNat
            have hk : y i + (k : ℤ) = t := by omega
            have h1 := hwalk k y i hy (hk.symm ▸ hyt) fun j hj =>
              hseg (y i + j) (by simp [min_eq_left hle]) (by simp [max_eq_right hle]; omega)
            have heq : (⟨Function.update y i (y i + (k : ℤ)), hk.symm ▸ hyt⟩ : {z // z ∈ Slab d 0 N}) =
                ⟨Function.update y i t, hyt⟩ := Subtype.ext (congrArg (Function.update y i) hk)
            rwa [heq] at h1
          · let k := (y i - t).toNat
            have hk : t + (k : ℤ) = y i := by omega
            have hup : Function.update (Function.update y i t) i (t + (k : ℤ)) = y := by
              funext j; by_cases hj : j = i
              · subst hj; simp [hk]
              · simp [hj]
            have hup_m : Function.update (Function.update y i t) i (Function.update y i t i + (k : ℤ)) ∈ Slab d 0 N := by
              rw [Function.update_self, hup]; exact hy
            have h1 := hwalk k (Function.update y i t) i hyt hup_m fun j hj => by
              have : Function.update (Function.update y i t) i (Function.update y i t i + (j : ℤ)) = Function.update y i (t + j) := by
                funext l; by_cases hl : l = i <;> simp [hl]
              rw [this]; exact hseg (t + j) (by simp [min_eq_right (not_le.mp hle).le]) (by simp [max_eq_left (not_le.mp hle).le]; omega)
            have heq : (⟨Function.update (Function.update y i t) i (Function.update y i t i + (k : ℤ)), hup_m⟩ : {z // z ∈ Slab d 0 N}) =
                ⟨y, hy⟩ := Subtype.ext (by dsimp only; rw [Function.update_self, hup])
            rw [heq] at h1; exact Relation.EqvGen.symm _ _ h1
        have hx_m := mem_Slab_iff.mp hx
        have hall_m : ∀ m ≤ d, ∃ hm : (fun j : Fin d => if j.val < m then x j else 0) ∈ Slab d 0 N,
            (regionGraph (Slab d 0 N)).connRel freePartition (fun _ => true) ⟨0, zero_mem_Slab d 0 N⟩
              ⟨fun j : Fin d => if j.val < m then x j else 0, hm⟩ := by
          intro m hm; induction m with
          | zero =>
            have h0 : (fun j : Fin d => if j.val < 0 then x j else (0 : ℤ)) = 0 := by funext j; simp
            have h0m : (fun j : Fin d => if j.val < 0 then x j else (0 : ℤ)) ∈ Slab d 0 N := by rw [h0]; exact zero_mem_Slab d 0 N
            exact ⟨h0m, by have : (⟨_, h0m⟩ : {z // z ∈ Slab d 0 N}) = ⟨0, zero_mem_Slab d 0 N⟩ := Subtype.ext h0; rw [this]; exact Relation.EqvGen.refl _⟩
          | succ m ih =>
            obtain ⟨hxm, hcr⟩ := ih (Nat.le_of_succ_le hm)
            let im : Fin d := ⟨m, hm⟩
            let xm : Site d := fun j => if j.val < m then x j else 0
            let xm1 : Site d := fun j => if j.val < m + 1 then x j else 0
            have hup : Function.update xm im (x im) = xm1 := by
              funext j; by_cases hj : j = im
              · subst hj; simp [xm, xm1, im]
              · have : j.val ≠ m := fun h => hj (Fin.ext h)
                rw [Function.update_of_ne hj]; dsimp only [xm, xm1]
                by_cases hlt : j.val < m <;> [simp [hlt, Nat.lt_succ_of_lt hlt]; simp [hlt, show ¬ j.val < m + 1 by omega]]
            have hxm1_m : xm1 ∈ Slab d 0 N := by
              rw [mem_Slab_iff]; exact ⟨fun j hj => by dsimp only [xm1]; split_ifs; exact hx_m.1 j hj; simp,
                fun j hj => by dsimp only [xm1]; split_ifs; exact hx_m.2 j hj; simp⟩
            have hst := haxis xm im hxm (x im) (hup ▸ hxm1_m) fun s hs1 hs2 => by
              have h0m : xm im = 0 := by dsimp only [xm, im]; simp
              rw [h0m] at hs1 hs2; rw [mem_Slab_iff]
              exact ⟨fun j hj => by
                by_cases hji : j = im
                · subst hji; rw [Function.update_self]; have := hx_m.1 im hj
                  have := min_le_iff.mp hs1; have := le_max_iff.mp hs2; exact ⟨by omega, by omega⟩
                · rw [Function.update_of_ne hji]; exact (mem_Slab_iff.mp hxm).1 j hj,
              fun j hj => by
                by_cases hji : j = im
                · subst hji; rw [Function.update_self]; have := hx_m.2 im hj
                  have := min_le_iff.mp hs1; have := le_max_iff.mp hs2; exact ⟨by omega, by omega⟩
                · rw [Function.update_of_ne hji]; exact (mem_Slab_iff.mp hxm).2 j hj⟩
            have heq : (⟨Function.update xm im (x im), hup ▸ hxm1_m⟩ : {z // z ∈ Slab d 0 N}) = ⟨xm1, hxm1_m⟩ := Subtype.ext hup
            rw [heq] at hst; exact ⟨hxm1_m, Relation.EqvGen.trans _ _ _ hcr hst⟩
        obtain ⟨hxd, hcr⟩ := hall_m d le_rfl
        have heq : (⟨fun j => if j.val < d then x j else 0, hxd⟩ : {z // z ∈ Slab d 0 N}) = ⟨x, hx⟩ :=
          Subtype.ext (by funext j; simp [j.isLt])
        rwa [heq] at hcr
      unfold fkEventProb fkProb fkZ
      simp only [hw, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
      have hqne : q ^ (regionGraph (Slab d 0 N)).compCount freePartition (fun _ => true) ≠ 0 := by positivity
      rw [Finset.sum_eq_single (fun _ => true)]
      · simp [hconn, hqne]
      · intro ω _ hne; simp [hne]
      · simp
    exact lt_of_lt_of_le one_pos (le_csInf ⟨slabFreeConnProb d 0 1 1 q 0, 1, le_rfl, 0, zero_mem_Slab d 0 1, rfl⟩ hge)
  let mid := (pc d q + phat_c d q) / 2
  have hpc_lt_mid : pc d q < mid := by dsimp only [mid]; linarith
  have hmid_lt_phat : mid < phat_c d q := by dsimp only [mid]; linarith
  obtain ⟨p_lo0, hp_lo0_mem, hp_lo0_lt⟩ := exists_lt_of_csInf_lt
    (s := {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < theta d p q})
    ⟨1, ⟨zero_le_one, le_rfl⟩, hth1⟩ hpc_lt_mid
  have hpc_le_plo0 : pc d q ≤ p_lo0 := csInf_le ⟨0, fun _ hp => hp.1.1⟩ hp_lo0_mem
  let p_lo := (p_lo0 + mid) / 2
  have hpc_lt_plo : pc d q < p_lo := by dsimp only [p_lo]; linarith
  have hp_lo_lt : p_lo < mid := by dsimp only [p_lo]; linarith
  have hplo_pos : 0 < p_lo := lt_of_le_of_lt hpc_nn hpc_lt_plo
  have hplo_lt1 : p_lo < 1 := lt_of_lt_of_le (hp_lo_lt.trans hmid_lt_phat) hphat_le1
  have hplo_th : 0 < theta d p_lo q :=
    lt_of_lt_of_le hp_lo0_mem.2
      (theta_mono_p d hp_lo0_mem.1.1 (by dsimp only [p_lo]; linarith) hplo_lt1.le hq)
  obtain ⟨p_hi', hp_hi'_gt, hp_hi'_lt1, hp_hi'_th⟩ :=
    theta_right_continuous d hplo_pos hplo_lt1 hq (by linarith [hplo_th] : 0 < 0.04 * theta d p_lo q)
  let p_hi := min p_hi' ((p_lo + phat_c d q) / 2)
  have hphi_gt : p_lo < p_hi := lt_min hp_hi'_gt (by dsimp only [mid, p_lo] at hp_lo_lt ⊢; linarith)
  have hphi_lt : p_hi < phat_c d q := lt_of_le_of_lt (min_le_right _ _) (by dsimp only [mid, p_lo] at hp_lo_lt ⊢; linarith)
  have hphi_lt1 : p_hi < 1 := lt_of_lt_of_le hphi_lt hphat_le1
  have hphi_th : theta d p_hi q ≤ 1.04 * theta d p_lo q :=
    (theta_mono_p d (hplo_pos.trans hphi_gt).le (min_le_left _ _) hp_hi'_lt1.le hq).trans (by linarith)
  exact ⟨p_lo, p_hi, hpc_lt_plo, hphi_gt, hphi_lt, hplo_pos, hphi_lt1, hplo_th, hphi_th⟩

/-! ### 2. Finite-Volume Chebyshev Density Bound (Replaces Birkhoff Ergodicity) -/

/-- If `Λ₁ ⊆ Λ₂` and `x ∈ Λ₁`, any open path inside `Λ₂` from `x` to `∂Λ₂` restricts to an open
path inside `Λ₁` from `x` to `∂Λ₁`. -/
lemma arm_restrict_to_subbox {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    {x : Site d} (hx : x ∈ Λ₁)
    (hbd_sub : ∀ z : Site d, z ∈ Λ₁ → z ∈ innerBoundary Λ₂ → z ∈ innerBoundary Λ₁)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂})
    (harm : ∃ y : {z : Site d // z ∈ Λ₂}, y.1 ∈ innerBoundary Λ₂ ∧
      (regionGraph Λ₂).connRel freePartition ω ⟨x, hsub hx⟩ y) :
    ∃ y : {z : Site d // z ∈ Λ₁}, y.1 ∈ innerBoundary Λ₁ ∧
      (regionGraph Λ₁).connRel freePartition
        (fun e => ω ⟨e.1, by
          have he := e.2; unfold inducedEdges at he ⊢
          rcases Finset.mem_filter.mp he with ⟨hp, hd'⟩
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd'⟩⟩)
        ⟨x, hx⟩ y := by
  let res : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁} := fun e => ω ⟨e.1, by
    have he := e.2; unfold inducedEdges at he ⊢
    rcases Finset.mem_filter.mp he with ⟨hp, hd'⟩
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd'⟩⟩
  let P (a b : {z : Site d // z ∈ Λ₂}) : Prop :=
    (∃ (ha : a.1 ∈ Λ₁) (hb : b.1 ∈ Λ₁),
      (regionGraph Λ₁).connRel freePartition res ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
    ((∀ ha : a.1 ∈ Λ₁, ∃ w : {z : Site d // z ∈ Λ₁}, w.1 ∈ innerBoundary Λ₁ ∧
        (regionGraph Λ₁).connRel freePartition res ⟨a.1, ha⟩ w) ∧
     (∀ hb : b.1 ∈ Λ₁, ∃ w : {z : Site d // z ∈ Λ₁}, w.1 ∈ innerBoundary Λ₁ ∧
        (regionGraph Λ₁).connRel freePartition res ⟨b.1, hb⟩ w))
  have hP : ∀ a b, (regionGraph Λ₂).connRel freePartition ω a b → P a b := by
    intro a b h; induction h with
    | rel u v huv =>
      rcases huv with rfl | ⟨e, he, hend⟩
      · by_cases hu : u.1 ∈ Λ₁
        · exact Or.inl ⟨hu, hu, Relation.EqvGen.refl _⟩
        · exact Or.inr ⟨fun h => (hu h).elim, fun h => (hu h).elim⟩
      · by_cases hu : u.1 ∈ Λ₁ <;> by_cases hv : v.1 ∈ Λ₁
        · have he1 : e.1 ∈ inducedEdges Λ₁ := by
            rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
            · have hs : e.1.1 = u.1 := congrArg (fun z => z.val) h1
              have hd' : stepPos e.1.1 e.1.2 = v.1 := congrArg (fun z => z.val) h2
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hu, Finset.mem_univ _⟩, hd'.symm ▸ hv⟩
            · have hs : e.1.1 = v.1 := congrArg (fun z => z.val) h2
              have hd' : stepPos e.1.1 e.1.2 = u.1 := congrArg (fun z => z.val) h1
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hv, Finset.mem_univ _⟩, hd'.symm ▸ hu⟩
          refine Or.inl ⟨hu, hv, Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he1⟩, he, ?_⟩)⟩
          rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · exact Or.inl ⟨Subtype.ext (congrArg (fun z => z.val) h1), Subtype.ext (congrArg (fun z => z.val) h2)⟩
          · exact Or.inr ⟨Subtype.ext (congrArg (fun z => z.val) h2), Subtype.ext (congrArg (fun z => z.val) h1)⟩
        · refine Or.inr ⟨fun _ => ⟨⟨u.1, hu⟩, ?_, Relation.EqvGen.refl _⟩, fun h => (hv h).elim⟩
          rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · have hs : e.1.1 = u.1 := congrArg (fun z => z.val) h1
            have hd' : stepPos e.1.1 e.1.2 = v.1 := congrArg (fun z => z.val) h2
            exact Finset.mem_filter.mpr ⟨hu, e.1.2, Or.inl (by rwa [hs] at hd' ▸ hv)⟩
          · have hs : e.1.1 = v.1 := congrArg (fun z => z.val) h2
            have hd' : stepPos e.1.1 e.1.2 = u.1 := congrArg (fun z => z.val) h1
            have hbk : Function.update u.1 e.1.2 (u.1 e.1.2 - 1) = v.1 := by
              funext j; dsimp only [stepPos] at hd'; by_cases hj : j = e.1.2
              · subst hj; rw [Function.update_self, ← hd', Function.update_self, hs]; ring
              · rw [Function.update_of_ne hj, ← hd', Function.update_of_ne hj, hs]
            exact Finset.mem_filter.mpr ⟨hu, e.1.2, Or.inr (hbk.symm ▸ hv)⟩
        · refine Or.inr ⟨fun h => (hu h).elim, fun _ => ⟨⟨v.1, hv⟩, ?_, Relation.EqvGen.refl _⟩⟩
          rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · have hs : e.1.1 = u.1 := congrArg (fun z => z.val) h1
            have hd' : stepPos e.1.1 e.1.2 = v.1 := congrArg (fun z => z.val) h2
            have hbk : Function.update v.1 e.1.2 (v.1 e.1.2 - 1) = u.1 := by
              funext j; dsimp only [stepPos] at hd'; by_cases hj : j = e.1.2
              · subst hj; rw [Function.update_self, ← hd', Function.update_self, hs]; ring
              · rw [Function.update_of_ne hj, ← hd', Function.update_of_ne hj, hs]
            exact Finset.mem_filter.mpr ⟨hv, e.1.2, Or.inr (hbk.symm ▸ hu)⟩
          · have hs : e.1.1 = v.1 := congrArg (fun z => z.val) h2
            have hd' : stepPos e.1.1 e.1.2 = u.1 := congrArg (fun z => z.val) h1
            exact Finset.mem_filter.mpr ⟨hv, e.1.2, Or.inl (by rwa [hs] at hd' ▸ hu)⟩
        · exact Or.inr ⟨fun h => (hu h).elim, fun h => (hv h).elim⟩
    | refl u => by_cases hu : u.1 ∈ Λ₁; exact Or.inl ⟨hu, hu, Relation.EqvGen.refl _⟩; exact Or.inr ⟨fun h => (hu h).elim, fun h => (hu h).elim⟩
    | symm _ _ _ ih => rcases ih with ⟨ha, hb, h⟩ | ⟨h1, h2⟩; exact Or.inl ⟨hb, ha, Relation.EqvGen.symm _ _ h⟩; exact Or.inr ⟨h2, h1⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨ha, hb, h1⟩ | ⟨h1, h2⟩ <;> rcases ih2 with ⟨hb', hc, h2'⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨ha, hc, Relation.EqvGen.trans _ _ _ h1 h2'⟩
      · exact Or.inr ⟨fun _ => by obtain ⟨w, hw, hrw⟩ := h3 hb; exact ⟨w, hw, Relation.EqvGen.trans _ _ _ h1 hrw⟩, h4⟩
      · exact Or.inr ⟨h1, fun _ => by obtain ⟨w, hw, hrw⟩ := h2 hb'; exact ⟨w, hw, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2') hrw⟩⟩
      · exact Or.inr ⟨h1, h4⟩
  obtain ⟨y, hyb, hr⟩ := harm
  rcases hP ⟨x, hsub hx⟩ y hr with ⟨_, hy, h⟩ | ⟨h0, _⟩
  · exact ⟨⟨y.1, hy⟩, hbd_sub y.1 hy hyb, h⟩
  · exact h0 hx

/-- Translation invariance of `wiredArmProb`. -/
lemma wiredArmProb_eq_translate {d : ℕ} (x : Site d) (R : ℕ) (p q : ℝ) :
    wiredArmProb d R p q =
    (regionGraph (translateRegion x (Box d R))).fkEventProb
      (wiredPartition (translateRegion x (Box d R))) p q
      (fun ω => ∃ y : {z : Site d // z ∈ translateRegion x (Box d R)},
        y.1 ∈ innerBoundary (translateRegion x (Box d R)) ∧
        (regionGraph (translateRegion x (Box d R))).connRel freePartition ω
          ⟨x, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d R)⟩ y) := by
  classical
  have htr := (regionTranslateIso x (Box d R) true).fkEventProb_eq p q
    (fun ω => ∃ y : {z : Site d // z ∈ translateRegion x (Box d R)},
      y.1 ∈ innerBoundary (translateRegion x (Box d R)) ∧
      (regionGraph (translateRegion x (Box d R))).connRel freePartition ω
        ⟨x, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d R)⟩ y)
  simp only [↓reduceIte] at htr
  rw [htr]; unfold wiredArmProb fkEventProb
  refine Finset.sum_congr rfl fun ω _ => ?_
  let isoF := regionTranslateIso x (Box d R) false
  have hiff : (∃ y : {z : Site d // z ∈ Box d R}, y.1 ∈ innerBoundary (Box d R) ∧
      (regionGraph (Box d R)).connRel freePartition ω ⟨0, zero_mem_Box d R⟩ y) ↔
    (∃ y : {z : Site d // z ∈ translateRegion x (Box d R)},
      y.1 ∈ innerBoundary (translateRegion x (Box d R)) ∧
      (regionGraph (translateRegion x (Box d R))).connRel freePartition
        (isoF.pushCfg ω)
        ⟨x, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d R)⟩ y) := by
    constructor
    · rintro ⟨y, hyb, hr⟩
      refine ⟨isoF.vertEquiv y, ?_, ?_⟩
      · rw [innerBoundary_translateRegion, mem_translateRegion_iff]
        change x + y.1 - x ∈ innerBoundary (Box d R); simpa using hyb
      · have h1 := (isoF.connRel_iff ω ⟨0, zero_mem_Box d R⟩ y).mp hr
        have hsrc : isoF.vertEquiv ⟨0, zero_mem_Box d R⟩ =
            ⟨x, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d R)⟩ :=
          Subtype.ext (by change x + 0 = x; simp)
        rw [hsrc] at h1
        exact h1
    · rintro ⟨y, hyb, hr⟩
      refine ⟨isoF.vertEquiv.symm y, ?_, ?_⟩
      · rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hyb; exact hyb
      · have hsrc : isoF.vertEquiv ⟨0, zero_mem_Box d R⟩ =
            ⟨x, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d R)⟩ :=
          Subtype.ext (by change x + 0 = x; simp)
        have hdst : isoF.vertEquiv (isoF.vertEquiv.symm y) = y := isoF.vertEquiv.apply_symm_apply y
        have h1 : (regionGraph (translateRegion x (Box d R))).connRel freePartition
            (isoF.pushCfg ω) (isoF.vertEquiv ⟨0, zero_mem_Box d R⟩)
            (isoF.vertEquiv (isoF.vertEquiv.symm y)) := by
          rwa [hsrc, hdst]
        exact (isoF.connRel_iff ω ⟨0, zero_mem_Box d R⟩ (isoF.vertEquiv.symm y)).mpr h1
  by_cases h : ∃ y : {z : Site d // z ∈ Box d R}, y.1 ∈ innerBoundary (Box d R) ∧
      (regionGraph (Box d R)).connRel freePartition ω ⟨0, zero_mem_Box d R⟩ y
  · have h' := hiff.mp h
    exact (if_pos h).trans (by
      change (regionGraph (Box d R)).fkProb (wiredPartition (Box d R)) p q ω =
        @ite ℝ _ (Classical.propDecidable _) _ _
      exact (if_pos h').symm)
  · have h' : ¬ _ := mt hiff.mpr h
    exact (if_neg h).trans (by
      change (0 : ℝ) = @ite ℝ _ (Classical.propDecidable _) _ _
      exact (if_neg h').symm)

set_option maxHeartbeats 800000 in
/-- **Finite-volume Chebyshev density bound**: under `φ^1_{B_N, p, q}`, if `M` is chosen so
`(wiredArmProb d M p q)^2 - (theta d p q)^2 < η^2 * δ / 2` and `Q ⊆ B_N` satisfies
`Q + B_M ⊆ B_N` and `(4 * M + 1)^d / |Q| < η^2 * δ / 2`, then
`φ^1_{B_N, p, q}(∑_{x ∈ Q} 1_{x ↔ ∂B_N} < (theta d p q - η) * |Q|) < δ`. -/
theorem wired_box_density_chebyshev {d : ℕ} (hd : 0 < d) {N M : ℕ}
    {p q η δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (hη : 0 < η) (hδ : 0 < δ)
    (Q : Finset (Site d)) (hQ_ne : Q.Nonempty)
    (hQ_in : ∀ x ∈ Q, translateRegion x (Box d M) ⊆ Box d N)
    (hM_err : wiredArmProb d M p q ^ 2 - theta d p q ^ 2 < η ^ 2 * δ / 2)
    (hQ_err : ((4 * M + 1 : ℝ) ^ d) / (Q.card : ℝ) < η ^ 2 * δ / 2) :
    let armBN (x : Site d) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)}) : Prop :=
      ∃ hx : x ∈ Box d N, ∃ y : {z : Site d // z ∈ Box d N}, y.1 ∈ innerBoundary (Box d N) ∧
        (regionGraph (Box d N)).connRel freePartition ω ⟨x, hx⟩ y
    (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q
      (fun ω => (∑ x ∈ Q, @ite ℝ (armBN x ω) (Classical.propDecidable _) 1 0) < (theta d p q - η) * (Q.card : ℝ)) < δ := by
  classical
  intro armBN
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let μ := (regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q
  let I (x : Site d) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)}) : ℝ :=
    if armBN x ω then 1 else 0
  let X (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)}) : ℝ :=
    ∑ x ∈ Q, I x ω
  have hθ_nn : 0 ≤ theta d p q := theta_nonneg d hp0.le hp1.le hq
  -- Mean lower bound: for every `x ∈ Q`, `E[I x] ≥ theta d p q` (since `x + B_M ⊆ B_N`, any path
  -- from `x` to `∂B_N` contains a path from `x` to `x + ∂B_{2N}`).
  have hmean_x : ∀ x ∈ Q, theta d p q ≤ (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q (I x) := by
    intro x hx
    have hx_in : x ∈ Box d N := hQ_in x hx (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d M))
    have hsub_big : Box d N ⊆ translateRegion x (Box d (2 * N)) := by
      intro z hz; rw [mem_translateRegion_iff, mem_Box_iff]; intro j
      have h1 := mem_Box_iff.mp hz j; have h2 := mem_Box_iff.mp hx_in j
      simp only [Pi.sub_apply]; constructor <;> omega
    have hθ_le := theta_le_wiredArmProb d (2 * N) hp0.le hp1.le hq
    -- Every arm from `x` to `∂(x + B_{2N})` inside `x + B_{2N}` hits `∂B_N` inside `B_N`!
    have hbd_big : ∀ z : Site d, z ∈ Box d N →
        z ∈ innerBoundary (translateRegion x (Box d (2 * N))) → z ∈ innerBoundary (Box d N) := by
      intro z hm hz
      rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff] at hz
      obtain ⟨_, j, hpos | hneg⟩ := hz
      · have h1 := mem_Box_iff.mp hx_in j; have h2 := mem_Box_iff.mp hm j
        simp only [Pi.sub_apply] at hpos; exact mem_innerBoundary_Box_iff.mpr ⟨hm, j, Or.inl (by omega)⟩
      · have h1 := mem_Box_iff.mp hx_in j; have h2 := mem_Box_iff.mp hm j
        simp only [Pi.sub_apply] at hneg; exact mem_innerBoundary_Box_iff.mpr ⟨hm, j, Or.inr (by omega)⟩
    have hle_big := region_le_wired hsub_big (wiredPartition (translateRegion x (Box d (2 * N))))
      (fun u v huv => by
        rcases huv with rfl | ⟨hu, hv⟩
        · exact Or.inl rfl
        · have hout : ∀ z : Site d, z ∈ innerBoundary (translateRegion x (Box d (2 * N))) →
              z ∉ Box d N ∨ z ∈ innerBoundary (Box d N) := fun z hz =>
            if hm : z ∈ Box d N then Or.inr (hbd_big z hm hz) else Or.inl hm
          rcases hout u.1 hu with h1 | h1 <;> rcases hout v.1 hv with h2 | h2
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))) hp0 hp1 hq (armBN x) (by
        rintro ω₁ ω₂ hle ⟨hx', y, hyb, hr⟩
        refine ⟨hx', y, hyb, ?_⟩
        have hm : ∀ a b, (regionGraph (Box d N)).connRel freePartition ω₁ a b →
            (regionGraph (Box d N)).connRel freePartition ω₂ a b := by
          intro a b h; induction h with
          | rel u v huv => exact Relation.EqvGen.rel u v (huv.elim Or.inl fun ⟨e, he, hend⟩ => Or.inr ⟨e, hle e he, hend⟩)
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        exact hm _ _ hr)
    have hprob_eq : (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q (I x) =
        (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q (armBN x) := by
      unfold fkExpect fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only [I]; by_cases h : armBN x ω <;> simp [h]
    rw [hprob_eq]
    refine hθ_le.trans (le_trans ?_ hle_big)
    rw [wiredArmProb_eq_translate x (2 * N) p q]
    refine (regionGraph (translateRegion x (Box d (2 * N)))).fkEventProb_mono _ hp0.le hp1.le hq0 ?_
    rintro ω harm
    exact ⟨hx_in, arm_restrict_to_subbox hsub_big hx_in hbd_big ω harm⟩
  -- Mean of `X` ≥ `θ |Q|`.
  have hmean_X : theta d p q * (Q.card : ℝ) ≤ (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q X := by
    calc theta d p q * (Q.card : ℝ)
        = ∑ _x ∈ Q, theta d p q := by simp [mul_comm]
      _ ≤ ∑ x ∈ Q, (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q (I x) :=
          Finset.sum_le_sum hmean_x
      _ = (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q X := by
          unfold fkExpect X; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  -- Pair second moment bound for distant `x, y ∈ Q` (`supDist x y > 2 * M`).
  have hpair_far : ∀ x ∈ Q, ∀ y ∈ Q, 2 * M < supDist x y →
      (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q (fun ω => I x ω * I y ω) ≤
      wiredArmProb d M p q ^ 2 := by
    intro x hx y hy hfar
    let Bx := translateRegion x (Box d M)
    let By := translateRegion y (Box d M)
    have hBx_sub : Bx ⊆ Box d N := hQ_in x hx
    have hBy_sub : By ⊆ Box d N := hQ_in y hy
    have hdisj_e : Disjoint (inducedEdges Bx) (inducedEdges By) := by
      refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      have hx1 := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      have hy1 := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
      rw [mem_translateRegion_iff, mem_Box_iff_supDist] at hx1 hy1
      have hx1' : supDist e.1 x ≤ M := by
        simpa only [supDist, Pi.sub_apply, Pi.zero_apply, sub_zero] using hx1
      have hy1' : supDist e.1 y ≤ M := by
        simpa only [supDist, Pi.sub_apply, Pi.zero_apply, sub_zero] using hy1
      have htri := supDist_triangle x e.1 y
      rw [supDist_comm x e.1] at htri
      exact not_le_of_gt hfar (htri.trans (by omega))
    -- Any `armBN x` implies local `M`-arm in `Bx`, and same for `y` in `By`.
    -- Condition outside `E_x = inducedEdges Bx`!
    let Ex : Finset {e : LatticeEdge d // e ∈ inducedEdges (Box d N)} :=
      Finset.univ.filter fun e => e.1 ∈ inducedEdges Bx
    let armBx (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)}) : Prop :=
      ∃ z : {w : Site d // w ∈ Bx}, z.1 ∈ innerBoundary Bx ∧
        (regionGraph Bx).connRel freePartition
          (fun e => ω ⟨e.1, by
            have he := e.2; unfold inducedEdges at he ⊢
            rcases Finset.mem_filter.mp he with ⟨hp, hd'⟩
            rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBx_sub h1, h2⟩, hBx_sub hd'⟩⟩)
          ⟨x, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d M)⟩ z
    let armBy (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)}) : Prop :=
      ∃ z : {w : Site d // w ∈ By}, z.1 ∈ innerBoundary By ∧
        (regionGraph By).connRel freePartition
          (fun e => ω ⟨e.1, by
            have he := e.2; unfold inducedEdges at he ⊢
            rcases Finset.mem_filter.mp he with ⟨hp, hd'⟩
            rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBy_sub h1, h2⟩, hBy_sub hd'⟩⟩)
          ⟨y, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d M)⟩ z
    have hbd_sub : ∀ (w : Site d) (hw : w ∈ Q),
        ∀ z : Site d, z ∈ translateRegion w (Box d M) →
          z ∈ innerBoundary (Box d N) → z ∈ innerBoundary (translateRegion w (Box d M)) := by
      intro w hw z hz hzb
      rw [mem_innerBoundary_Box_iff] at hzb
      rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff]
      obtain ⟨_, j, hpos | hneg⟩ := hzb
      · have hzm := mem_Box_iff.mp (mem_translateRegion_iff.mp hz) j
        have hw_max := mem_Box_iff.mp (hQ_in w hw (mem_translateRegion_iff.mpr (by
          change Function.update w j (w j + (M : ℤ)) - w ∈ Box d M
          rw [mem_Box_iff]; intro i; by_cases hi : i = j <;> simp [hi]))) j
        simp only [Function.update_self] at hw_max
        simp only [Pi.sub_apply] at hzm ⊢
        exact ⟨mem_translateRegion_iff.mp hz, j, Or.inl (by omega)⟩
      · have hzm := mem_Box_iff.mp (mem_translateRegion_iff.mp hz) j
        have hw_min := mem_Box_iff.mp (hQ_in w hw (mem_translateRegion_iff.mpr (by
          change Function.update w j (w j - (M : ℤ)) - w ∈ Box d M
          rw [mem_Box_iff]; intro i; by_cases hi : i = j <;> simp [hi]))) j
        simp only [Function.update_self] at hw_min
        simp only [Pi.sub_apply] at hzm ⊢
        exact ⟨mem_translateRegion_iff.mp hz, j, Or.inr (by omega)⟩
    let armLoc (w : Site d) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (translateRegion w (Box d M))}) : Prop :=
      ∃ z : {u : Site d // u ∈ translateRegion w (Box d M)},
        z.1 ∈ innerBoundary (translateRegion w (Box d M)) ∧
        (regionGraph (translateRegion w (Box d M))).connRel freePartition ω
          ⟨w, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d M)⟩ z
    have harmLoc_inc : ∀ w, ∀ ω₁ ω₂, ω₁ ≤ ω₂ → armLoc w ω₁ → armLoc w ω₂ := by
      rintro w ω₁ ω₂ hle ⟨z, hzb, hr⟩; refine ⟨z, hzb, ?_⟩
      have hm : ∀ a b, (regionGraph (translateRegion w (Box d M))).connRel freePartition ω₁ a b →
          (regionGraph (translateRegion w (Box d M))).connRel freePartition ω₂ a b := by
        intro a b hh; induction hh with
        | rel u v huv => exact Relation.EqvGen.rel u v (huv.elim Or.inl fun ⟨e, he, hend⟩ => Or.inr ⟨e, hle e he, hend⟩)
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      exact hm _ _ hr
    have hmul := region_le_wired_mul_outside hBx_sub (wiredPartition (Box d N))
      (fun u v huv => by
        rcases huv with rfl | ⟨hu, hv⟩
        · exact Or.inl rfl
        · have hout : ∀ z : Site d, z ∈ innerBoundary (Box d N) →
              z ∉ Bx ∨ z ∈ innerBoundary Bx := fun z hz =>
            if hm : z ∈ Bx then Or.inr (hbd_sub x hx z hm hz) else Or.inl hm
          rcases hout u.1 hu with h1 | h1 <;> rcases hout v.1 hv with h2 | h2
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      hp0 hp1 hq (armLoc x) (harmLoc_inc x) armBy
      (fun ω₁ ω₂ hEq => by
        have hres : (fun e : {e : LatticeEdge d // e ∈ inducedEdges By} => ω₁ ⟨e.1, by
          have he := e.2; unfold inducedEdges at he ⊢
          rcases Finset.mem_filter.mp he with ⟨hp, hd'⟩
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBy_sub h1, h2⟩, hBy_sub hd'⟩⟩) =
        (fun e : {e : LatticeEdge d // e ∈ inducedEdges By} => ω₂ ⟨e.1, by
          have he := e.2; unfold inducedEdges at he ⊢
          rcases Finset.mem_filter.mp he with ⟨hp, hd'⟩
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBy_sub h1, h2⟩, hBy_sub hd'⟩⟩) :=
          funext fun e => hEq _ (Finset.disjoint_right.mp hdisj_e e.2)
        dsimp only [armBy]; rw [hres])
    have hprob_y : (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q armBy ≤
        wiredArmProb d M p q := by
      have h := region_le_wired hBy_sub (wiredPartition (Box d N))
        (fun u v huv => by
          rcases huv with rfl | ⟨hu, hv⟩
          · exact Or.inl rfl
          · have hout : ∀ z : Site d, z ∈ innerBoundary (Box d N) →
                z ∉ By ∨ z ∈ innerBoundary By := fun z hz =>
              if hm : z ∈ By then Or.inr (hbd_sub y hy z hm hz) else Or.inl hm
            rcases hout u.1 hu with h1 | h1 <;> rcases hout v.1 hv with h2 | h2
            · exact Or.inr (Or.inl ⟨h1, h2⟩)
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
            · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
        hp0 hp1 hq (armLoc y) (harmLoc_inc y)
      exact h.trans_eq (wiredArmProb_eq_translate y M p q).symm
    have hle_ev : (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q (fun ω => I x ω * I y ω) ≤
        (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q
          (fun ω => armLoc x (fun e => ω ⟨e.1, by
            have he := e.2; unfold inducedEdges at he ⊢
            rcases Finset.mem_filter.mp he with ⟨hp, hd'⟩
            rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBx_sub h1, h2⟩, hBx_sub hd'⟩⟩) ∧ armBy ω) := by
      unfold fkExpect fkEventProb
      refine Finset.sum_le_sum fun ω _ => ?_
      dsimp only [I]
      by_cases h1 : armBN x ω <;> by_cases h2 : armBN y ω
      · have hx' := arm_restrict_to_subbox hBx_sub (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d M)) (hbd_sub x hx) ω h1.2
        have hy' := arm_restrict_to_subbox hBy_sub (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d M)) (hbd_sub y hy) ω h2.2
        rw [if_pos h1, if_pos h2, mul_one, mul_one,
          show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from if_pos ⟨hx', hy'⟩]
      · rw [if_pos h1, if_neg h2, mul_zero, mul_zero]
        split_ifs
        · exact (regionGraph (Box d N)).fkProb_nonneg _ hp0.le hp1.le hq0 ω
        · exact le_rfl
      · rw [if_neg h1, if_pos h2, zero_mul, mul_zero]
        split_ifs
        · exact (regionGraph (Box d N)).fkProb_nonneg _ hp0.le hp1.le hq0 ω
        · exact le_rfl
      · rw [if_neg h1, if_neg h2, zero_mul, mul_zero]
        split_ifs
        · exact (regionGraph (Box d N)).fkProb_nonneg _ hp0.le hp1.le hq0 ω
        · exact le_rfl
    have hw_nn : 0 ≤ wiredArmProb d M p q := wiredArmProb_nonneg d M hp0.le hp1.le hq
    exact hle_ev.trans (hmul.trans (by
      rw [← wiredArmProb_eq_translate x M p q, sq]
      exact mul_le_mul_of_nonneg_left hprob_y hw_nn))
  -- Combine via Chebyshev's inequality!
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ_ne.card_pos
  have hnear_card : ∀ x ∈ Q, ((Q.filter (fun y => supDist x y ≤ 2 * M)).card : ℝ) ≤ (4 * M + 1 : ℝ) ^ d := by
    intro x _
    have hsub_ball : Q.filter (fun y => supDist x y ≤ 2 * M) ⊆ translateRegion x (Box d (2 * M)) := by
      intro y hy; rw [Finset.mem_filter] at hy
      rw [mem_translateRegion_iff, mem_Box_iff_supDist]
      have hcomm : supDist (y - x) 0 = supDist x y := by
        calc supDist (y - x) 0 = supDist y x := by simp [supDist]
          _ = supDist x y := supDist_comm y x
      rw [hcomm]; exact hy.2
    have hcard_tr : (translateRegion x (Box d (2 * M))).card = (4 * M + 1) ^ d := by
      unfold translateRegion; rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), card_Box]; ring_nf
    exact_mod_cast (Finset.card_le_card hsub_ball).trans_eq hcard_tr
  have hpair_sum : (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q (fun ω => X ω ^ 2) ≤
      (Q.card : ℝ) * (4 * M + 1 : ℝ) ^ d + (Q.card : ℝ) ^ 2 * wiredArmProb d M p q ^ 2 := by
    have hsq : ∀ ω, X ω ^ 2 = ∑ x ∈ Q, ∑ y ∈ Q, I x ω * I y ω := fun ω => by
      dsimp only [X]; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    have hswap : (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q (fun ω => X ω ^ 2) =
        ∑ x ∈ Q, ∑ y ∈ Q, (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q (fun ω => I x ω * I y ω) := by
      unfold fkExpect; simp_rw [hsq, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [hswap]
    have hle1 : ∀ x ∈ Q,
        ∑ y ∈ Q, (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q (fun ω => I x ω * I y ω) ≤
        (4 * M + 1 : ℝ) ^ d + (Q.card : ℝ) * wiredArmProb d M p q ^ 2 := by
      intro x hx
      rw [← Finset.sum_filter_add_sum_filter_not Q (fun y => supDist x y ≤ 2 * M)]
      have hnear : ∑ y ∈ Q.filter (fun y => supDist x y ≤ 2 * M),
          (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q (fun ω => I x ω * I y ω) ≤
          (4 * M + 1 : ℝ) ^ d := by
        calc ∑ y ∈ Q.filter (fun y => supDist x y ≤ 2 * M),
              (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q (fun ω => I x ω * I y ω)
            ≤ ∑ _y ∈ Q.filter (fun y => supDist x y ≤ 2 * M), (1 : ℝ) := by
              refine Finset.sum_le_sum fun y _ => ?_
              unfold fkExpect
              calc ∑ ω, (regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q ω * (I x ω * I y ω)
                  ≤ ∑ ω, (regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q ω * 1 :=
                    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
                      (by dsimp only [I]; split_ifs <;> norm_num)
                      ((regionGraph (Box d N)).fkProb_nonneg _ hp0.le hp1.le hq0 ω)
                _ = 1 := by simp [(regionGraph (Box d N)).sum_fkProb_eq_one _ hp0.le hp1.le hq0]
          _ = ((Q.filter (fun y => supDist x y ≤ 2 * M)).card : ℝ) := by simp
          _ ≤ (4 * M + 1 : ℝ) ^ d := hnear_card x hx
      have hfar : ∑ y ∈ Q.filter (fun y => ¬ supDist x y ≤ 2 * M),
          (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q (fun ω => I x ω * I y ω) ≤
          (Q.card : ℝ) * wiredArmProb d M p q ^ 2 := by
        calc ∑ y ∈ Q.filter (fun y => ¬ supDist x y ≤ 2 * M),
              (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q (fun ω => I x ω * I y ω)
            ≤ ∑ _y ∈ Q.filter (fun y => ¬ supDist x y ≤ 2 * M), wiredArmProb d M p q ^ 2 :=
              Finset.sum_le_sum fun y hy => by
                rw [Finset.mem_filter] at hy; exact hpair_far x hx y hy.1 (not_le.mp hy.2)
          _ = ((Q.filter (fun y => ¬ supDist x y ≤ 2 * M)).card : ℝ) * wiredArmProb d M p q ^ 2 := by simp
          _ ≤ (Q.card : ℝ) * wiredArmProb d M p q ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le Q _) (sq_nonneg _)
      exact add_le_add hnear hfar
    calc ∑ x ∈ Q, ∑ y ∈ Q, (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q (fun ω => I x ω * I y ω)
        ≤ ∑ _x ∈ Q, ((4 * M + 1 : ℝ) ^ d + (Q.card : ℝ) * wiredArmProb d M p q ^ 2) := Finset.sum_le_sum hle1
      _ = (Q.card : ℝ) * (4 * M + 1 : ℝ) ^ d + (Q.card : ℝ) ^ 2 * wiredArmProb d M p q ^ 2 := by simp; ring
  have hvar : (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q
      (fun ω => (X ω - (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q X) ^ 2) ≤
      (Q.card : ℝ) * (4 * M + 1 : ℝ) ^ d + (Q.card : ℝ) ^ 2 * (wiredArmProb d M p q ^ 2 - theta d p q ^ 2) := by
    set m := (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q X
    have hsum1 := (regionGraph (Box d N)).sum_fkProb_eq_one (wiredPartition (Box d N)) hp0.le hp1.le hq0
    have hexp : (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q (fun ω => (X ω - m) ^ 2) =
        (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q (fun ω => X ω ^ 2) - m ^ 2 := by
      unfold fkExpect
      have h1 : ∀ ω, (regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q ω * (X ω - m) ^ 2 =
          (regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q ω * X ω ^ 2 -
          2 * m * ((regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q ω * X ω) +
          m ^ 2 * (regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q ω := fun ω => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1]
      change _ - 2 * m * m + m ^ 2 * 1 = _ - m ^ 2; ring
    have hm_sq : (theta d p q * (Q.card : ℝ)) ^ 2 ≤ m ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hθ_nn hQ_pos.le) hmean_X 2
    rw [hexp]; linarith
  have hX_eq : ∀ ω, (∑ x ∈ Q, @ite ℝ (armBN x ω) (Classical.propDecidable _) 1 0) = X ω := fun ω =>
    Finset.sum_congr rfl fun x _ => by dsimp only [I]; by_cases h : armBN x ω <;> simp [h]
  have hcheb : (η * (Q.card : ℝ)) ^ 2 *
      (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q
        (fun ω => (∑ x ∈ Q, @ite ℝ (armBN x ω) (Classical.propDecidable _) 1 0) < (theta d p q - η) * (Q.card : ℝ)) ≤
      (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q
        (fun ω => (X ω - (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q X) ^ 2) := by
    unfold fkEventProb fkExpect; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    set m := (regionGraph (Box d N)).fkExpect (wiredPartition (Box d N)) p q X
    by_cases h : (∑ x ∈ Q, @ite ℝ (armBN x ω) (Classical.propDecidable _) 1 0) < (theta d p q - η) * (Q.card : ℝ)
    · rw [show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from if_pos h]
      rw [hX_eq ω] at h
      have hdiff : η * (Q.card : ℝ) ≤ m - X ω := by linarith
      have hsq : (η * (Q.card : ℝ)) ^ 2 ≤ (X ω - m) ^ 2 := by
        calc (η * (Q.card : ℝ)) ^ 2 ≤ (m - X ω) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hη.le hQ_pos.le) hdiff 2
          _ = (X ω - m) ^ 2 := by ring
      calc (η * (Q.card : ℝ)) ^ 2 * (regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q ω
          = (regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q ω * (η * (Q.card : ℝ)) ^ 2 := mul_comm _ _
        _ ≤ (regionGraph (Box d N)).fkProb (wiredPartition (Box d N)) p q ω * (X ω - m) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq ((regionGraph (Box d N)).fkProb_nonneg _ hp0.le hp1.le hq0 ω)
    · rw [show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from if_neg h, mul_zero]
      exact mul_nonneg ((regionGraph (Box d N)).fkProb_nonneg _ hp0.le hp1.le hq0 ω) (sq_nonneg _)
  have hden_pos : 0 < (η * (Q.card : ℝ)) ^ 2 := by positivity
  have hlt_rhs : (Q.card : ℝ) * (4 * M + 1 : ℝ) ^ d +
      (Q.card : ℝ) ^ 2 * (wiredArmProb d M p q ^ 2 - theta d p q ^ 2) <
      δ * (η * (Q.card : ℝ)) ^ 2 := by
    have h1 : (4 * M + 1 : ℝ) ^ d < η ^ 2 * δ / 2 * (Q.card : ℝ) :=
      (div_lt_iff₀ hQ_pos).mp hQ_err
    have h2 := mul_lt_mul_of_pos_left h1 hQ_pos
    have h3 := mul_lt_mul_of_pos_left hM_err (sq_pos_of_pos hQ_pos)
    linarith
  have hfinal : (η * (Q.card : ℝ)) ^ 2 *
      (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q
        (fun ω => (∑ x ∈ Q, @ite ℝ (armBN x ω) (Classical.propDecidable _) 1 0) < (theta d p q - η) * (Q.card : ℝ)) <
      δ * (η * (Q.card : ℝ)) ^ 2 :=
    (hcheb.trans hvar).trans_lt hlt_rhs
  have hfinal' : (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q
      (fun ω => (∑ x ∈ Q, @ite ℝ (armBN x ω) (Classical.propDecidable _) 1 0) < (theta d p q - η) * (Q.card : ℝ)) *
      (η * (Q.card : ℝ)) ^ 2 < δ * (η * (Q.card : ℝ)) ^ 2 := by linarith
  exact lt_of_mul_lt_mul_right hfinal' hden_pos.le

/-! ### 3. Periodic Torus Graph `torusGraph d M` -/

/-- Site on the periodic torus `(ℤ/(2M+1)ℤ)^d`. -/
abbrev TorusSite (d M : ℕ) := Fin d → Fin (2 * M + 1)

/-- Positive unit step on the torus in coordinate `i`. -/
def torusStepPos {d M : ℕ} (x : TorusSite d M) (i : Fin d) : TorusSite d M :=
  Function.update x i ⟨(x i + 1) % (2 * M + 1), Nat.mod_lt _ (by omega)⟩

/-- Periodic torus graph `𝕋_M` with vertex set `TorusSite d M` and nearest-neighbor edges. -/
def torusGraph (d M : ℕ) : FinGraph (TorusSite d M) (TorusSite d M × Fin d) where
  src e := e.1
  dst e := torusStepPos e.1 e.2

/-- Exact translation isomorphism on `torusGraph d M` with free boundary `⊥`. -/
def torusShiftIso (d M : ℕ) (z : TorusSite d M) :
    FinGraphIso (torusGraph d M) (torusGraph d M) freePartition freePartition where
  vertEquiv :=
    { toFun := fun x i => ⟨(x i + z i) % (2 * M + 1), Nat.mod_lt _ (by omega)⟩
      invFun := fun x i => ⟨(x i + (2 * M + 1 - z i)) % (2 * M + 1), Nat.mod_lt _ (by omega)⟩
      left_inv := fun x => by
        funext i; apply Fin.ext; dsimp only
        have h1 : (z i : ℕ) < 2 * M + 1 := (z i).isLt
        have h2 : (x i : ℕ) < 2 * M + 1 := (x i).isLt
        rw [Nat.mod_add_mod, add_assoc, show (z i : ℕ) + (2 * M + 1 - z i) = 2 * M + 1 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      right_inv := fun x => by
        funext i; apply Fin.ext; dsimp only
        have h1 : (z i : ℕ) < 2 * M + 1 := (z i).isLt
        have h2 : (x i : ℕ) < 2 * M + 1 := (x i).isLt
        rw [Nat.mod_add_mod, add_assoc, show (2 * M + 1 - z i) + (z i : ℕ) = 2 * M + 1 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2] }
  edgeEquiv :=
    { toFun := fun e => (fun i => ⟨(e.1 i + z i) % (2 * M + 1), Nat.mod_lt _ (by omega)⟩, e.2)
      invFun := fun e => (fun i => ⟨(e.1 i + (2 * M + 1 - z i)) % (2 * M + 1), Nat.mod_lt _ (by omega)⟩, e.2)
      left_inv := fun e => by
        refine Prod.ext (funext fun i => Fin.ext ?_) rfl; dsimp only
        have h1 := (z i).isLt; have h2 := (e.1 i).isLt
        rw [Nat.mod_add_mod, add_assoc, show (z i : ℕ) + (2 * M + 1 - z i) = 2 * M + 1 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      right_inv := fun e => by
        refine Prod.ext (funext fun i => Fin.ext ?_) rfl; dsimp only
        have h1 := (z i).isLt; have h2 := (e.1 i).isLt
        rw [Nat.mod_add_mod, add_assoc, show (2 * M + 1 - z i) + (z i : ℕ) = 2 * M + 1 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2] }
  part_iff := fun u v => by
    change u = v ↔ _
    exact ⟨fun h => by rw [h], fun h => by
      funext i; have hi := congrArg Fin.val (congrFun h i)
      have h1 := (z i).isLt; have h2 := (u i).isLt; have h3 := (v i).isLt
      have h4 : ((u i : ℕ) + z i) % (2 * M + 1) = ((v i : ℕ) + z i) % (2 * M + 1) := hi
      have h5 := congrArg (fun k => (k + (2 * M + 1 - z i)) % (2 * M + 1)) h4
      rw [Nat.mod_add_mod, Nat.mod_add_mod, add_assoc, add_assoc,
        show (z i : ℕ) + (2 * M + 1 - z i) = 2 * M + 1 by omega,
        Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3] at h5
      exact Fin.ext h5⟩
  endpoints := fun e => Or.inl ⟨rfl, by
    funext i; apply Fin.ext
    change ↑(Function.update (fun j => (⟨(↑(e.1 j) + ↑(z j)) % (2 * M + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * M + 1))) e.2
        ⟨((↑(e.1 e.2) + ↑(z e.2)) % (2 * M + 1) + 1) % (2 * M + 1), Nat.mod_lt _ (by omega)⟩ i) =
      (↑(Function.update e.1 e.2 ⟨(↑(e.1 e.2) + 1) % (2 * M + 1), Nat.mod_lt _ (by omega)⟩ i) + ↑(z i)) % (2 * M + 1)
    by_cases h : i = e.2
    · subst h
      rw [Function.update_self, Function.update_self]
      change ((↑(e.1 e.2) + ↑(z e.2)) % (2 * M + 1) + 1) % (2 * M + 1) =
        ((↑(e.1 e.2) + 1) % (2 * M + 1) + ↑(z e.2)) % (2 * M + 1)
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; ring
    · rw [Function.update_of_ne h, Function.update_of_ne h]⟩

/-- Embed `Box d R` injectively into `TorusSite d M` for `R ≤ M` (`x ↦ (x + M) mod (2M+1)`). -/
def boxToTorus {d R M : ℕ} (hRM : R ≤ M) (x : {z : Site d // z ∈ Box d R}) : TorusSite d M :=
  fun i => ⟨(x.1 i + (M : ℤ)).toNat, by
    have h := mem_Box_iff.mp x.2 i; omega⟩

lemma boxToTorus_injective {d R M : ℕ} (hRM : R ≤ M) :
    Function.Injective (boxToTorus (d := d) hRM) := by
  intro x y h; apply Subtype.ext; funext i
  have hi := congrArg Fin.val (congrFun h i)
  dsimp only [boxToTorus] at hi
  have hx := mem_Box_iff.mp x.2 i
  have hy := mem_Box_iff.mp y.2 i
  omega

end FkSlab
