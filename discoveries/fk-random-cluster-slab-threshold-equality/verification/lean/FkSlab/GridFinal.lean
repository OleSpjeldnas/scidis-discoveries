import FkSlab.GridIter

/-!
# §6 Geometric Iteration, Free-Box Transfer, and §6.1 Good-Square Slab Bound

This module completes the end-to-end formalization of §6 of `proof.tex`:
1. `fk_open_edges_lower`: finite-energy lower bound `φ^0_{Λ, P, q}(∀ e ∈ F, ω e = true) ≥ (P / (P + q * (1 - P))) ^ |F|`.
2. `region_cond_free_le`: conditioning on edges outside `Λ₁ ⊆ Λ₂` gives a conditional law
   dominating `φ^0_{Λ₁}` and avoiding the interior of every strictly interior subbox.
3. `grid_iter_to_free_box`: geometric iteration (`fk_del_dist_integrated`,
   `fk_grid_kappa_lower`, `fk_grid_exponent_growth`) + integrated edge-discrepancy transfer
   to free `B_{2U}` (`U = m^{d + 1}`).
4. `good_square_slab_conn`: greedy distance-7 thinning + `GoodSquare.good_square_path_prob_ge_half`
   + `Grid.fk_good_square_sum_lt_half` + FKG endpoint attachment → uniform `c > 0` in `S(4U, N')`
   for all `N' ≥ 1` and all `x ∈ S(4U, N')`.
5. `phat_c_le_pc_of_seed`: derives `phat_c d q ≤ pc d q` from `exists_compact_gap_interval`
   and the seed theorem (`exists_seed_scale`).
-/

namespace FkSlab

open FinGraph

private lemma card_translateRegion {d : ℕ} (v : Site d) (Λ : Finset (Site d)) :
    (translateRegion v Λ).card = Λ.card :=
  Finset.card_image_of_injective _ fun _ _ h => by
    funext i; have := congrFun h i; simp only [Pi.add_apply] at this; omega

/-! ### 1. Finite-energy lower bound for opening a prescribed set of edges -/

/-- Under any finite FK measure `φ^ξ_{p, q}` (`0 < p < 1`, `1 ≤ q`), every prescribed edge set
`F` is simultaneously open with probability at least `(p / (p + q * (1 - p))) ^ F.card`. -/
lemma fkEventProb_open_finset_ge {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) (F : Finset E) :
    (p / (p + q * (1 - p))) ^ F.card ≤ G.fkEventProb ξ p q (fun ω => ∀ e ∈ F, ω e = true) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let p_min : ℝ := p / (p + q * (1 - p))
  have hden_pos : 0 < p + q * (1 - p) := by positivity
  have hpmin_pos : 0 < p_min := div_pos hp0 hden_pos
  have hsingle : ∀ (e : E) (B : Config E → Prop),
      (∀ ω₁ ω₂, (∀ e', e' ≠ e → ω₁ e' = ω₂ e') → (B ω₁ ↔ B ω₂)) →
      p_min * G.fkEventProb ξ p q B ≤ G.fkEventProb ξ p q (fun ω => ω e = true ∧ B ω) := by
    intro e B hB_ext
    have hZ_pos : 0 < G.fkZ ξ p q := G.fkZ_pos ξ hp0 hp1 hq0
    -- Pair each `ω` with `ω e = false` with `ω' = Function.update ω e true`.
    let S0 : Finset (Config E) := Finset.univ.filter fun ω => ω e = false ∧ B ω
    have hsum0 : G.fkEventProb ξ p q (fun ω => ω e = false ∧ B ω) =
        ∑ ω ∈ S0, G.fkProb ξ p q ω := by
      unfold fkEventProb; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun ω _ => by by_cases h : ω e = false ∧ B ω <;> simp [h]
    have hsum1 : G.fkEventProb ξ p q (fun ω => ω e = true ∧ B ω) =
        ∑ ω ∈ S0, G.fkProb ξ p q (Function.update ω e true) := by
      unfold fkEventProb
      rw [show (∑ ω : Config E, @ite ℝ ((fun ω => ω e = true ∧ B ω) ω) (Classical.propDecidable _) (G.fkProb ξ p q ω) 0) =
          ∑ ω ∈ Finset.univ.filter (fun ω => ω e = true ∧ B ω), G.fkProb ξ p q ω by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun ω _ => by by_cases h : ω e = true ∧ B ω <;> simp [h]]
      refine Finset.sum_bij (fun ω _ => Function.update ω e false) ?_ ?_ ?_ ?_
      · intro ω hω; rcases Finset.mem_filter.mp hω with ⟨_, _, hB⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self _ _ _,
          (hB_ext ω _ fun e' hne => (Function.update_of_ne hne false ω).symm).mp hB⟩
      · intro a ha b hb hab
        have h1 : a e = true := (Finset.mem_filter.mp ha).2.1
        have h2 : b e = true := (Finset.mem_filter.mp hb).2.1
        funext e'; by_cases he : e' = e
        · subst he; rw [h1, h2]
        · have := congrFun hab e'; rwa [Function.update_of_ne he, Function.update_of_ne he] at this
      · intro ω hω; rcases Finset.mem_filter.mp hω with ⟨_, h0, hB⟩
        refine ⟨Function.update ω e true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self _ _ _,
          (hB_ext ω _ fun e' hne => (Function.update_of_ne hne true ω).symm).mp hB⟩, ?_⟩
        funext e'; by_cases he : e' = e
        · subst he; simp [h0]
        · simp [Function.update_of_ne he]
      · intro ω hω; have h1 : ω e = true := (Finset.mem_filter.mp hω).2.1
        congr 1; funext e'; by_cases he : e' = e
        · subst he; simp [h1]
        · simp [Function.update_of_ne he]
    have hratio : ∀ ω ∈ S0, p * G.fkProb ξ p q ω ≤ q * (1 - p) * G.fkProb ξ p q (Function.update ω e true) := by
      intro ω hω; have h0 : ω e = false := (Finset.mem_filter.mp hω).2.1
      have hr := G.fkWeight_ratio_flip ξ hp0 hp1 hq0 ω e
      have hf0 : flipTo ω e false = ω := by
        funext e'; dsimp only [flipTo]; by_cases h' : e' = e
        · subst h'; simp [h0]
        · simp [h']
      have hf1 : flipTo ω e true = Function.update ω e true := by
        funext e'; unfold flipTo Function.update; split_ifs <;> rfl
      rw [hf0, hf1] at hr
      unfold fkProb
      -- `fkWeight (flip true) ≥ p / (q * (1 - p)) * fkWeight ω`.
      have hw_le : p * G.fkWeight ξ p q ω ≤ q * (1 - p) * G.fkWeight ξ p q (Function.update ω e true) := by
        have hq1p : 0 < q * (1 - p) := mul_pos hq0 (sub_pos.mpr hp1)
        have hw0_pos : 0 < G.fkWeight ξ p q ω := G.fkWeight_pos ξ hp0 hp1 hq0 ω
        split_ifs at hr with hc
        · have h1 : (1 - p) * G.fkWeight ξ p q (Function.update ω e true) = p * G.fkWeight ξ p q ω := by
            field_simp [hw0_pos.ne', (sub_pos.mpr hp1).ne'] at hr; linarith
          nlinarith [hq, mul_nonneg (sub_pos.mpr hp1).le (G.fkWeight_nonneg ξ hp0.le hp1.le hq0.le (Function.update ω e true))]
        · field_simp [hw0_pos.ne', hq0.ne', (sub_pos.mpr hp1).ne'] at hr; linarith
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right hw_le hZ_pos.le
    have htot : G.fkEventProb ξ p q (fun ω => ω e = false ∧ B ω) +
        G.fkEventProb ξ p q (fun ω => ω e = true ∧ B ω) = G.fkEventProb ξ p q B := by
      unfold fkEventProb; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => by cases h : ω e <;> by_cases hB : B ω <;> simp [h, hB]
    have hsum_r : p * G.fkEventProb ξ p q (fun ω => ω e = false ∧ B ω) ≤
        q * (1 - p) * G.fkEventProb ξ p q (fun ω => ω e = true ∧ B ω) := by
      rw [hsum0, hsum1, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum hratio
    dsimp only [p_min]; rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    nlinarith [htot, hsum_r]
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.card_empty, pow_zero]
    unfold fkEventProb; simp [G.sum_fkProb_eq_one ξ hp0.le hp1.le hq0]
  | @insert e F' he ih =>
    rw [Finset.card_insert_of_notMem he, pow_succ']
    have hs := hsingle e (fun ω => ∀ e' ∈ F', ω e' = true) (fun ω₁ ω₂ heq => by
      constructor <;> intro h e' he' <;> [rw [← heq e' (fun h' => he (h' ▸ he'))]; rw [heq e' (fun h' => he (h' ▸ he'))]] <;> exact h e' he')
    have hrew : G.fkEventProb ξ p q (fun ω => ∀ e' ∈ insert e F', ω e' = true) =
        G.fkEventProb ξ p q (fun ω => ω e = true ∧ ∀ e' ∈ F', ω e' = true) := by
      unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
      have hiff : (∀ e' ∈ insert e F', ω e' = true) ↔ (ω e = true ∧ ∀ e' ∈ F', ω e' = true) :=
        ⟨fun h => ⟨h e (Finset.mem_insert_self _ _), fun e' he' => h e' (Finset.mem_insert_of_mem he')⟩,
         fun ⟨h1, h2⟩ e' he' => (Finset.mem_insert.mp he').elim (· ▸ h1) (h2 e')⟩
      by_cases h : ∀ e' ∈ insert e F', ω e' = true
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
    rw [hrew]; exact (mul_le_mul_of_nonneg_left ih hpmin_pos.le).trans hs

/-! ### 2. Axis-aligned lattice path opening inside any box/slab -/

/-- Any two sites `a, b` in a `Slab d L N` can be connected inside `Slab d L N` by opening a
prescribed set of at most `∑_j (b j - a j).natAbs` edges. -/
lemma exists_slab_path_edges {d L N : ℕ} {a b : Site d}
    (ha : a ∈ Slab d L N) (hb : b ∈ Slab d L N) :
    ∃ F : Finset {e : LatticeEdge d // e ∈ inducedEdges (Slab d L N)},
      F.card ≤ ∑ j : Fin d, (b j - a j).natAbs ∧
      ∀ ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Slab d L N)},
        (∀ e ∈ F, ω e = true) →
        (regionGraph (Slab d L N)).connRel freePartition ω ⟨a, ha⟩ ⟨b, hb⟩ := by
  let mix (k : ℕ) : Site d := fun j => if j.val < k then b j else a j
  have hmix_mem : ∀ k, mix k ∈ Slab d L N := fun k => by
    rw [mem_Slab_iff] at ha hb ⊢
    exact ⟨fun j hj => by dsimp only [mix]; split_ifs; exact hb.1 j hj; exact ha.1 j hj,
      fun j hj => by dsimp only [mix]; split_ifs; exact hb.2 j hj; exact ha.2 j hj⟩
  have hseg : ∀ (k : ℕ) (hk : k < d),
      ∃ Fk : Finset {e : LatticeEdge d // e ∈ inducedEdges (Slab d L N)},
        Fk.card ≤ (b ⟨k, hk⟩ - a ⟨k, hk⟩).natAbs ∧
        ∀ ω, (∀ e ∈ Fk, ω e = true) →
          (regionGraph (Slab d L N)).connRel freePartition ω ⟨mix k, hmix_mem k⟩ ⟨mix (k + 1), hmix_mem (k + 1)⟩ := by
    intro k hk
    let jk : Fin d := ⟨k, hk⟩
    have hwalk : ∀ (m : ℕ) (t : ℤ), (t - a jk).natAbs = m →
        min (a jk) (b jk) ≤ t → t ≤ max (a jk) (b jk) →
        ∃ hm : Function.update (mix k) jk t ∈ Slab d L N,
        ∃ Ft : Finset {e : LatticeEdge d // e ∈ inducedEdges (Slab d L N)},
          Ft.card ≤ m ∧
          ∀ ω, (∀ e ∈ Ft, ω e = true) →
            (regionGraph (Slab d L N)).connRel freePartition ω ⟨mix k, hmix_mem k⟩ ⟨Function.update (mix k) jk t, hm⟩ := by
      intro m; induction m with
      | zero =>
        intro t ht _ _
        have heq : Function.update (mix k) jk t = mix k := by
          funext j; by_cases hj : j = jk
          · subst hj; simp only [Function.update_self, mix, jk]; rw [ite_eq_right (lt_irrefl k)]
            have ht' : (t - a ⟨k, hk⟩).natAbs = 0 := ht; omega
          · exact Function.update_of_ne hj _ _
        exact ⟨heq.symm ▸ hmix_mem k, ∅, Nat.zero_le _, fun _ _ => by
          have : (⟨Function.update (mix k) jk t, heq.symm ▸ hmix_mem k⟩ : {w // w ∈ Slab d L N}) = ⟨mix k, hmix_mem k⟩ :=
            Subtype.ext heq
          rw [this]; exact Relation.EqvGen.refl _⟩
      | succ m ihm =>
        intro t ht hlo hhi
        let t' : ℤ := if a jk ≤ t then t - 1 else t + 1
        obtain ⟨hm', Ft', hcard', hconn'⟩ := ihm t' (by dsimp only [t']; split_ifs <;> omega)
          (by dsimp only [t']; split_ifs <;> omega) (by dsimp only [t']; split_ifs <;> omega)
        have hm : Function.update (mix k) jk t ∈ Slab d L N := by
          rw [mem_Slab_iff] at ha hb ⊢
          exact ⟨fun j hj => by
              by_cases hjj : j = jk
              · subst hjj; rw [Function.update_self]; have := ha.1 jk hj; have := hb.1 jk hj; constructor <;> omega
              · rw [Function.update_of_ne hjj]; exact (mem_Slab_iff.mp (hmix_mem k)).1 j hj,
            fun j hj => by
              by_cases hjj : j = jk
              · subst hjj; rw [Function.update_self]; have := ha.2 jk hj; have := hb.2 jk hj; constructor <;> omega
              · rw [Function.update_of_ne hjj]; exact (mem_Slab_iff.mp (hmix_mem k)).2 j hj⟩
        by_cases hat : a jk ≤ t
        · have ht'_eq : t' = t - 1 := if_pos hat
          have hst : stepPos (Function.update (mix k) jk t') jk = Function.update (mix k) jk t := by
            funext j; dsimp only [stepPos]; by_cases hj : j = jk
            · subst hj; simp [ht'_eq]
            · simp [hj]
          have he : (Function.update (mix k) jk t', jk) ∈ inducedEdges (Slab d L N) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm', Finset.mem_univ _⟩, hst.symm ▸ hm⟩
          refine ⟨hm, insert ⟨_, he⟩ Ft', (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard' 1), fun ω hopen => ?_⟩
          exact Relation.EqvGen.trans _ _ _ (hconn' ω fun e he' => hopen e (Finset.mem_insert_of_mem he'))
            (Relation.EqvGen.rel _ _ (Or.inr ⟨⟨_, he⟩, hopen _ (Finset.mem_insert_self _ _), Or.inl ⟨rfl, Subtype.ext hst⟩⟩))
        · have ht'_eq : t' = t + 1 := if_neg hat
          have hst : stepPos (Function.update (mix k) jk t) jk = Function.update (mix k) jk t' := by
            funext j; dsimp only [stepPos]; by_cases hj : j = jk
            · subst hj; simp [ht'_eq]
            · simp [hj]
          have he : (Function.update (mix k) jk t, jk) ∈ inducedEdges (Slab d L N) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm, Finset.mem_univ _⟩, hst.symm ▸ hm'⟩
          refine ⟨hm, insert ⟨_, he⟩ Ft', (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard' 1), fun ω hopen => ?_⟩
          exact Relation.EqvGen.trans _ _ _ (hconn' ω fun e he' => hopen e (Finset.mem_insert_of_mem he'))
            (Relation.EqvGen.rel _ _ (Or.inr ⟨⟨_, he⟩, hopen _ (Finset.mem_insert_self _ _), Or.inr ⟨rfl, Subtype.ext hst⟩⟩))
    obtain ⟨hm, Fk, hcard, hconn⟩ := hwalk (b jk - a jk).natAbs (b jk) rfl (min_le_right _ _) (le_max_right _ _)
    have heq_m : Function.update (mix k) jk (b jk) = mix (k + 1) := by
      funext j; by_cases hj : j = jk
      · subst hj; simp [mix, jk]
      · rw [Function.update_of_ne hj]; dsimp only [mix]
        have hne : j.val ≠ k := fun h => hj (Fin.ext h)
        by_cases hlt : j.val < k
        · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
        · rw [if_neg hlt, if_neg (show ¬ j.val < k + 1 by omega)]
    exact ⟨Fk, hcard, fun ω hopen => by
      have h1 := hconn ω hopen
      have hsub : (⟨Function.update (mix k) jk (b jk), hm⟩ : {w // w ∈ Slab d L N}) = ⟨mix (k + 1), hmix_mem (k + 1)⟩ :=
        Subtype.ext heq_m
      rwa [hsub] at h1⟩
  have hprefix : ∀ m ≤ d,
      ∃ Fm : Finset {e : LatticeEdge d // e ∈ inducedEdges (Slab d L N)},
        Fm.card ≤ ∑ j : Fin d, (if j.val < m then (b j - a j).natAbs else 0) ∧
        ∀ ω, (∀ e ∈ Fm, ω e = true) →
          (regionGraph (Slab d L N)).connRel freePartition ω ⟨a, ha⟩ ⟨mix m, hmix_mem m⟩ := by
    intro m hm; induction m with
    | zero =>
      have : mix 0 = a := by funext j; simp [mix]
      exact ⟨∅, by simp, fun _ _ => by
        have : (⟨mix 0, hmix_mem 0⟩ : {w // w ∈ Slab d L N}) = ⟨a, ha⟩ := Subtype.ext this
        rw [this]; exact Relation.EqvGen.refl _⟩
    | succ m ih =>
      obtain ⟨Fm, hc1, hcr1⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨Fk, hc2, hcr2⟩ := hseg m hm
      refine ⟨Fm ∪ Fk, (Finset.card_union_le _ _).trans ?_, fun ω hopen =>
        Relation.EqvGen.trans _ _ _ (hcr1 ω fun e he => hopen e (Finset.mem_union_left _ he))
          (hcr2 ω fun e he => hopen e (Finset.mem_union_right _ he))⟩
      have hsum : (∑ j : Fin d, if j.val < m + 1 then (b j - a j).natAbs else 0) =
          (∑ j : Fin d, if j.val < m then (b j - a j).natAbs else 0) + (b ⟨m, hm⟩ - a ⟨m, hm⟩).natAbs := by
        calc _ = ∑ j : Fin d, ((if j.val < m then (b j - a j).natAbs else 0) +
                (if j = ⟨m, hm⟩ then (b j - a j).natAbs else 0)) := Finset.sum_congr rfl fun j _ => by
                  by_cases h1 : j.val < m
                  · have hne : j ≠ ⟨m, hm⟩ := fun h => by subst h; exact lt_irrefl _ h1
                    simp [h1, Nat.lt_succ_of_lt h1, hne]
                  · by_cases h2 : j = ⟨m, hm⟩
                    · subst h2; simp
                    · have hne : j.val ≠ m := fun heq => h2 (Fin.ext heq)
                      have : ¬ j.val < m + 1 := by omega
                      simp [h1, h2, this]
          _ = _ := by rw [Finset.sum_add_distrib]; simp
      omega
  obtain ⟨Fd, hc, hcr⟩ := hprefix d le_rfl
  refine ⟨Fd, hc.trans_eq (Finset.sum_congr rfl fun j _ => if_pos j.isLt), fun ω hopen => ?_⟩
  have heq : (⟨mix d, hmix_mem d⟩ : {w // w ∈ Slab d L N}) = ⟨b, hb⟩ :=
    Subtype.ext (by funext j; simp [mix, j.isLt])
  rw [← heq]; exact hcr ω hopen

/-! ### 3. Conditional domination for a bad event supported on `Λ₁ ⊆ Λ₂` -/

/-- If `Λ₁ ⊆ Λ₂`, `ξ` is `freePartition` (so conditioning on edges outside `Λ₁` yields a partition
`ξ_ext` identifying only vertices on `∂Λ₁`), and `A` depends only on `E(Λ₁)` with
`∀ ξ_ext on ∂Λ₁, φ^{ξ_ext}_{Λ₁}(A) ≤ δ`, then for any event `B` depending only on `E(Λ₂) \ E(Λ₁)`,
`φ^0_{Λ₂, P, q}(A ∧ B) ≤ δ * φ^0_{Λ₂, P, q}(B)`. -/
lemma region_cond_any_le {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    {P q δ : ℝ} (hP0 : 0 < P) (hP1 : P < 1) (hq : 1 ≤ q)
    (A : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁} → Prop)
    (hA_bd : ∀ (ξ_ext : Setoid {x : Site d // x ∈ Λ₁}),
      ξ_ext ≤ wiredPartition Λ₁ →
      (regionGraph Λ₁).fkEventProb ξ_ext P q A ≤ δ)
    (B : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂} → Prop)
    (hB_ext : ∀ ω₁ ω₂, (∀ e : {e : LatticeEdge d // e ∈ inducedEdges Λ₂},
      e.1 ∉ inducedEdges Λ₁ → ω₁ e = ω₂ e) → (B ω₁ ↔ B ω₂)) :
    (regionGraph Λ₂).fkEventProb freePartition P q (fun ω => A (resRegionCfg hsub ω) ∧ B ω) ≤
    δ * (regionGraph Λ₂).fkEventProb freePartition P q B := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let E₂ := {e : LatticeEdge d // e ∈ inducedEdges Λ₂}
  let E₁ := {e : LatticeEdge d // e ∈ inducedEdges Λ₁}
  let E_ext := {e : LatticeEdge d // e ∈ inducedEdges Λ₂ \ inducedEdges Λ₁}
  let splitCfg : Config E₂ ≃ Config E₁ × Config E_ext :=
    { toFun := fun ω => (resRegionCfg hsub ω, fun e => ω ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)
      invFun := fun p e =>
        if h : e.1 ∈ inducedEdges Λ₁ then p.1 ⟨e.1, h⟩
        else p.2 ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
      left_inv := fun ω => by funext e; dsimp only [resRegionCfg]; split_ifs <;> rfl
      right_inv := fun ⟨ω1, ω2⟩ => by
        ext e
        · dsimp only [resRegionCfg]; rw [dif_pos e.2]
        · dsimp only; rw [dif_neg (Finset.mem_sdiff.mp e.2).2] }
  let combine (ω1 : Config E₁) (ω2 : Config E_ext) : Config E₂ := splitCfg.symm (ω1, ω2)
  have hcond : ∀ ω2 : Config E_ext,
      (∑ ω1 : Config E₁, if A ω1 then (regionGraph Λ₂).fkProb freePartition P q (combine ω1 ω2) else 0) ≤
      δ * (∑ ω1 : Config E₁, (regionGraph Λ₂).fkProb freePartition P q (combine ω1 ω2)) := by
    intro ω2
    let ω0 : Config E₂ := combine (fun _ => false) ω2
    let ξ_ext : Setoid {x : Site d // x ∈ Λ₁} :=
      { r := fun a b => (regionGraph Λ₂).connRel freePartition ω0 ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩
        iseqv :=
          { refl := fun _ => Relation.EqvGen.refl _
            symm := fun h => Relation.EqvGen.symm _ _ h
            trans := fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2 } }
    have hξ_le : ξ_ext ≤ wiredPartition Λ₁ := by
      intro a b hab
      by_cases heq : a = b
      · exact Or.inl heq
      · right
        have hstep : ∀ u v : {x : Site d // x ∈ Λ₂}, (regionGraph Λ₂).connRel freePartition ω0 u v →
            u = v ∨ (u.1 ∉ Λ₁ \ innerBoundary Λ₁ ∧ v.1 ∉ Λ₁ \ innerBoundary Λ₁) := by
          intro u v h; induction h with
          | rel p q hpq =>
            rcases hpq with rfl | ⟨e, he, hend⟩
            · exact Or.inl rfl
            · right
              have he_not1 : e.1 ∉ inducedEdges Λ₁ := by
                intro hm; have : ω0 e = false := by dsimp only [ω0, combine, splitCfg]; simp [hm]
                rw [this] at he; cases he
              have hnot_int : ∀ w : {x : Site d // x ∈ Λ₂},
                  (e.1.1 = w.1 ∨ stepPos e.1.1 e.1.2 = w.1) → w.1 ∉ Λ₁ \ innerBoundary Λ₁ := by
                intro w hw hmem; rcases Finset.mem_sdiff.mp hmem with ⟨hw1, hwnb⟩
                have hother : e.1.1 ∈ Λ₁ ∧ stepPos e.1.1 e.1.2 ∈ Λ₁ := by
                  rcases hw with hs | hd'
                  · refine ⟨hs.symm ▸ hw1, ?_⟩; by_contra hno
                    exact hwnb (Finset.mem_filter.mpr ⟨hw1, e.1.2, Or.inl (hs ▸ hno)⟩)
                  · refine ⟨?_, hd'.symm ▸ hw1⟩; by_contra hno
                    have hbk : Function.update w.1 e.1.2 (w.1 e.1.2 - 1) = e.1.1 := by
                      funext j; dsimp only [stepPos] at hd'; by_cases hj : j = e.1.2
                      · subst hj; rw [Function.update_self, ← hd', Function.update_self]; ring
                      · rw [Function.update_of_ne hj, ← hd', Function.update_of_ne hj]
                    exact hwnb (Finset.mem_filter.mpr ⟨hw1, e.1.2, Or.inr (hbk.symm ▸ hno)⟩)
                exact he_not1 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hother.1, Finset.mem_univ _⟩, hother.2⟩)
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨hnot_int p (Or.inl (congrArg Subtype.val h1)), hnot_int q (Or.inr (congrArg Subtype.val h2))⟩
              · exact ⟨hnot_int p (Or.inr (congrArg Subtype.val h2)), hnot_int q (Or.inl (congrArg Subtype.val h1))⟩
          | refl _ => exact Or.inl rfl
          | symm _ _ _ ih => exact ih.elim (fun e => Or.inl e.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
          | trans _ _ _ _ _ i1 i2 =>
            rcases i1 with rfl | ⟨h1, _⟩
            · exact i2
            · rcases i2 with rfl | ⟨_, h2⟩
              · exact Or.inr ⟨h1, by assumption⟩
              · exact Or.inr ⟨h1, h2⟩
        rcases hstep ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩ hab with h | ⟨h1, h2⟩
        · exact (heq (by exact Subtype.ext (by simpa using congrArg Subtype.val h))).elim
        · exact ⟨by by_contra hn; exact h1 (Finset.mem_sdiff.mpr ⟨a.2, hn⟩),
            by by_contra hn; exact h2 (Finset.mem_sdiff.mpr ⟨b.2, hn⟩)⟩
    have hconn_iff : ∀ (ω1 : Config E₁) (u v : {x : Site d // x ∈ Λ₁}),
        (regionGraph Λ₂).connRel freePartition (combine ω1 ω2) ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ ↔
        (regionGraph Λ₁).connRel ξ_ext ω1 u v := by
      intro ω1 u v; constructor
      · intro h
        let P (a b : {x : Site d // x ∈ Λ₂}) : Prop :=
          (regionGraph Λ₂).connRel freePartition ω0 a b ∨
          ∃ (p q : {x : Site d // x ∈ Λ₁}),
            (regionGraph Λ₂).connRel freePartition ω0 a ⟨p.1, hsub p.2⟩ ∧
            (regionGraph Λ₁).connRel ξ_ext ω1 p q ∧
            (regionGraph Λ₂).connRel freePartition ω0 ⟨q.1, hsub q.2⟩ b
        have hP : ∀ a b, (regionGraph Λ₂).connRel freePartition (combine ω1 ω2) a b → P a b := by
          intro a b hr; induction hr with
          | rel x y hxy =>
            rcases hxy with rfl | ⟨e, he, hend⟩
            · exact Or.inl (Relation.EqvGen.refl _)
            · by_cases he1 : e.1 ∈ inducedEdges Λ₁
              · have hs : e.1.1 ∈ Λ₁ := (Finset.mem_product.mp (Finset.mem_filter.mp he1).1).1
                have hd' : stepPos e.1.1 e.1.2 ∈ Λ₁ := (Finset.mem_filter.mp he1).2
                have hω1 : ω1 ⟨e.1, he1⟩ = true := by dsimp only [combine, splitCfg] at he; simpa [he1] using he
                rcases hend with ⟨hx, hy⟩ | ⟨hx, hy⟩
                · exact Or.inr ⟨⟨e.1.1, hs⟩, ⟨stepPos e.1.1 e.1.2, hd'⟩,
                    (show x = ⟨e.1.1, hsub hs⟩ from Subtype.ext (congrArg Subtype.val hx).symm) ▸ Relation.EqvGen.refl _,
                    Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he1⟩, hω1, Or.inl ⟨rfl, rfl⟩⟩),
                    (show y = ⟨stepPos e.1.1 e.1.2, hsub hd'⟩ from Subtype.ext (congrArg Subtype.val hy).symm) ▸ Relation.EqvGen.refl _⟩
                · exact Or.inr ⟨⟨stepPos e.1.1 e.1.2, hd'⟩, ⟨e.1.1, hs⟩,
                    (show x = ⟨stepPos e.1.1 e.1.2, hsub hd'⟩ from Subtype.ext (congrArg Subtype.val hy).symm) ▸ Relation.EqvGen.refl _,
                    Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he1⟩, hω1, Or.inr ⟨rfl, rfl⟩⟩),
                    (show y = ⟨e.1.1, hsub hs⟩ from Subtype.ext (congrArg Subtype.val hx).symm) ▸ Relation.EqvGen.refl _⟩
              · have hω0 : ω0 e = true := by dsimp only [ω0, combine, splitCfg] at he ⊢; simpa [he1] using he
                exact Or.inl (Relation.EqvGen.rel _ _ (Or.inr ⟨e, hω0, hend⟩))
          | refl _ => exact Or.inl (Relation.EqvGen.refl _)
          | symm _ _ _ ih =>
            rcases ih with h0 | ⟨p, q, h1, h2, h3⟩
            · exact Or.inl (Relation.EqvGen.symm _ _ h0)
            · exact Or.inr ⟨q, p, Relation.EqvGen.symm _ _ h3, Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩
          | trans _ _ _ _ _ i1 i2 =>
            rcases i1 with h01 | ⟨p1, q1, h11, h12, h13⟩ <;> rcases i2 with h02 | ⟨p2, q2, h21, h22, h23⟩
            · exact Or.inl (Relation.EqvGen.trans _ _ _ h01 h02)
            · exact Or.inr ⟨p2, q2, Relation.EqvGen.trans _ _ _ h01 h21, h22, h23⟩
            · exact Or.inr ⟨p1, q1, h11, h12, Relation.EqvGen.trans _ _ _ h13 h02⟩
            · have hq1p2 : ξ_ext.r q1 p2 := Relation.EqvGen.trans _ _ _ h13 h21
              exact Or.inr ⟨p1, q2, h11,
                Relation.EqvGen.trans _ _ _ h12 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hq1p2)) h22), h23⟩
        rcases hP _ _ h with h0 | ⟨p, q, h1, h2, h3⟩
        · exact Relation.EqvGen.rel _ _ (Or.inl h0)
        · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl h1))
            (Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.rel _ _ (Or.inl h3)))
      · intro h; induction h with
        | rel x y hxy =>
          rcases hxy with hr | ⟨e, he, hend⟩
          · exact connRel_mono_cfg _ freePartition (fun e' he' => by
              change (if h : e'.1 ∈ inducedEdges Λ₁ then false else ω2 ⟨e'.1, _⟩) = true at he'
              change (if h : e'.1 ∈ inducedEdges Λ₁ then ω1 ⟨e'.1, h⟩ else ω2 ⟨e'.1, _⟩) = true
              by_cases h1 : e'.1 ∈ inducedEdges Λ₁
              · rw [dite_eq_left h1] at he'; cases he'
              · rw [dite_eq_right h1] at he' ⊢; exact he') hr
          · have he2 : e.1 ∈ inducedEdges Λ₂ := by
              rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
              rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd'⟩
            have hω : combine ω1 ω2 ⟨e.1, he2⟩ = true := by
              change (if h : e.1 ∈ inducedEdges Λ₁ then ω1 ⟨e.1, h⟩ else ω2 ⟨e.1, _⟩) = true
              rw [dite_eq_left e.2]; exact he
            refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he2⟩, hω, ?_⟩)
            rcases hend with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact Or.inl ⟨Subtype.ext (congrArg (Subtype.val : {w // w ∈ Λ₁} → Site d) hx),
                Subtype.ext (congrArg (Subtype.val : {w // w ∈ Λ₁} → Site d) hy)⟩
            · exact Or.inr ⟨Subtype.ext (congrArg (Subtype.val : {w // w ∈ Λ₁} → Site d) hx),
                Subtype.ext (congrArg (Subtype.val : {w // w ∈ Λ₁} → Site d) hy)⟩
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    let Q_ext := (Finset.univ : Finset (Quotient (connSetoid (regionGraph Λ₂) freePartition ω0))).filter
      (fun c => ¬ ∃ u : {x : Site d // x ∈ Λ₁}, Quotient.mk _ ⟨u.1, hsub u.2⟩ = c)
    have hcomp_eq : ∀ ω1 : Config E₁,
        (regionGraph Λ₂).compCount freePartition (combine ω1 ω2) =
        (regionGraph Λ₁).compCount ξ_ext ω1 + Q_ext.card := by
      intro ω1
      let Q₁ := Quotient (connSetoid (regionGraph Λ₁) ξ_ext ω1)
      let Q₂ := Quotient (connSetoid (regionGraph Λ₂) freePartition (combine ω1 ω2))
      have hω0_le : ω0 ≤ combine ω1 ω2 := fun e' he' => by
        change (if h : e'.1 ∈ inducedEdges Λ₁ then false else ω2 ⟨e'.1, _⟩) = true at he'
        change (if h : e'.1 ∈ inducedEdges Λ₁ then ω1 ⟨e'.1, h⟩ else ω2 ⟨e'.1, _⟩) = true
        by_cases h1 : e'.1 ∈ inducedEdges Λ₁
        · rw [dite_eq_left h1] at he'; cases he'
        · rw [dite_eq_right h1] at he' ⊢; exact he'
      let f_in : Q₁ → Q₂ := Quotient.lift (fun u => Quotient.mk _ ⟨u.1, hsub u.2⟩)
        (fun u v huv => Quotient.sound ((hconn_iff ω1 u v).mpr huv))
      let f_out : Q_ext → Q₂ := fun c => Quotient.lift (fun x => Quotient.mk _ x)
        (fun x y hxy => Quotient.sound (connRel_mono_cfg _ freePartition hω0_le hxy)) c.1
      have hstep_reach : ∀ x z, (regionGraph Λ₂).connRel freePartition (combine ω1 ω2) x z →
          ((∃ p : {x : Site d // x ∈ Λ₁}, (regionGraph Λ₂).connRel freePartition ω0 ⟨p.1, hsub p.2⟩ x) ↔
           (∃ p : {x : Site d // x ∈ Λ₁}, (regionGraph Λ₂).connRel freePartition ω0 ⟨p.1, hsub p.2⟩ z)) := by
        intro x z hr; induction hr with
        | rel p q hpq =>
          rcases hpq with rfl | ⟨e, he, hend⟩
          · exact Iff.rfl
          · by_cases he1 : e.1 ∈ inducedEdges Λ₁
            · have hs : e.1.1 ∈ Λ₁ := (Finset.mem_product.mp (Finset.mem_filter.mp he1).1).1
              have hd' : stepPos e.1.1 e.1.2 ∈ Λ₁ := (Finset.mem_filter.mp he1).2
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨fun _ => ⟨⟨stepPos e.1.1 e.1.2, hd'⟩,
                    (show q = ⟨stepPos e.1.1 e.1.2, hsub hd'⟩ from Subtype.ext (congrArg Subtype.val h2).symm) ▸ Relation.EqvGen.refl _⟩,
                  fun _ => ⟨⟨e.1.1, hs⟩,
                    (show p = ⟨e.1.1, hsub hs⟩ from Subtype.ext (congrArg Subtype.val h1).symm) ▸ Relation.EqvGen.refl _⟩⟩
              · exact ⟨fun _ => ⟨⟨e.1.1, hs⟩,
                    (show q = ⟨e.1.1, hsub hs⟩ from Subtype.ext (congrArg Subtype.val h1).symm) ▸ Relation.EqvGen.refl _⟩,
                  fun _ => ⟨⟨stepPos e.1.1 e.1.2, hd'⟩,
                    (show p = ⟨stepPos e.1.1 e.1.2, hsub hd'⟩ from Subtype.ext (congrArg Subtype.val h2).symm) ▸ Relation.EqvGen.refl _⟩⟩
            · have hω0 : ω0 e = true := by dsimp only [ω0, combine, splitCfg] at he ⊢; simpa [he1] using he
              exact ⟨fun ⟨r, hr'⟩ => ⟨r, Relation.EqvGen.trans _ _ _ hr' (Relation.EqvGen.rel _ _ (Or.inr ⟨e, hω0, hend⟩))⟩,
                fun ⟨r, hr'⟩ => ⟨r, Relation.EqvGen.trans _ _ _ hr' (Relation.EqvGen.rel _ _ (Or.inr ⟨e, hω0, hend.symm⟩))⟩⟩
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
      have hbij : Function.Bijective (Sum.elim f_in f_out) := by
        constructor
        · rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) hab
          · induction a using Quotient.ind with
            | _ u =>
              induction b using Quotient.ind with
              | _ v => exact congrArg Sum.inl (Quotient.sound ((hconn_iff ω1 u v).mp (Quotient.exact hab)))
          · exfalso
            induction a using Quotient.ind with
            | _ u =>
              induction b using Quotient.ind with
              | _ y =>
                obtain ⟨p, hp⟩ := (hstep_reach _ _ (Quotient.exact hab)).mp ⟨u, Relation.EqvGen.refl _⟩
                exact (Finset.mem_filter.mp hb).2 ⟨p, Quotient.sound hp⟩
          · exfalso
            induction a using Quotient.ind with
            | _ y =>
              induction b using Quotient.ind with
              | _ u =>
                obtain ⟨p, hp⟩ := (hstep_reach _ _ (Relation.EqvGen.symm _ _ (Quotient.exact hab))).mp ⟨u, Relation.EqvGen.refl _⟩
                exact (Finset.mem_filter.mp ha).2 ⟨p, Quotient.sound hp⟩
          · induction a using Quotient.ind with
            | _ x =>
              induction b using Quotient.ind with
              | _ y =>
                have hno_hit : ∀ z w, (regionGraph Λ₂).connRel freePartition (combine ω1 ω2) z w →
                    (¬ ∃ p : {x : Site d // x ∈ Λ₁}, (regionGraph Λ₂).connRel freePartition ω0 ⟨p.1, hsub p.2⟩ z) →
                    (regionGraph Λ₂).connRel freePartition ω0 z w := by
                  intro z w hr; induction hr with
                  | rel p q hpq =>
                    intro hnz; rcases hpq with rfl | ⟨e, he, hend⟩
                    · exact Relation.EqvGen.refl _
                    · by_cases he1 : e.1 ∈ inducedEdges Λ₁
                      · exfalso
                        have hs : e.1.1 ∈ Λ₁ := (Finset.mem_product.mp (Finset.mem_filter.mp he1).1).1
                        have hd' : stepPos e.1.1 e.1.2 ∈ Λ₁ := (Finset.mem_filter.mp he1).2
                        rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩
                        · exact hnz ⟨⟨e.1.1, hs⟩, (show p = ⟨e.1.1, hsub hs⟩ from Subtype.ext (congrArg Subtype.val h1).symm) ▸ Relation.EqvGen.refl _⟩
                        · exact hnz ⟨⟨stepPos e.1.1 e.1.2, hd'⟩, (show p = ⟨stepPos e.1.1 e.1.2, hsub hd'⟩ from Subtype.ext (congrArg Subtype.val h2).symm) ▸ Relation.EqvGen.refl _⟩
                      · have hω0 : ω0 e = true := by dsimp only [ω0, combine, splitCfg] at he ⊢; simpa [he1] using he
                        exact Relation.EqvGen.rel _ _ (Or.inr ⟨e, hω0, hend⟩)
                  | refl _ => intro _; exact Relation.EqvGen.refl _
                  | symm _ _ hr' ih =>
                    intro hnz
                    exact Relation.EqvGen.symm _ _ (ih fun h => hnz ((hstep_reach _ _ hr').mp h))
                  | trans _ _ _ _ _ i1 i2 =>
                    intro hnz; have h1 := i1 hnz
                    exact Relation.EqvGen.trans _ _ _ h1 (i2 fun ⟨p, hp⟩ => hnz ⟨p, Relation.EqvGen.trans _ _ _ hp (Relation.EqvGen.symm _ _ h1)⟩)
                have hnx : ¬ ∃ p : {x : Site d // x ∈ Λ₁}, (regionGraph Λ₂).connRel freePartition ω0 ⟨p.1, hsub p.2⟩ x :=
                  fun ⟨p, hp⟩ => (Finset.mem_filter.mp ha).2 ⟨p, Quotient.sound hp⟩
                exact congrArg Sum.inr (Subtype.ext (Quotient.sound (hno_hit x y (Quotient.exact hab) hnx)))
        · intro q; induction q using Quotient.ind with
          | _ y =>
            by_cases hex : ∃ p : {x : Site d // x ∈ Λ₁}, (regionGraph Λ₂).connRel freePartition ω0 ⟨p.1, hsub p.2⟩ y
            · obtain ⟨p, hp⟩ := hex
              exact ⟨Sum.inl (Quotient.mk _ p), Quotient.sound (connRel_mono_cfg _ freePartition hω0_le hp)⟩
            · exact ⟨Sum.inr ⟨Quotient.mk _ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨p, hp⟩ => hex ⟨p, Quotient.exact hp⟩⟩⟩, rfl⟩
      unfold compCount
      have := Fintype.card_of_bijective hbij
      rw [Fintype.card_sum, Fintype.card_coe] at this; exact this.symm
    let c_ext : ℝ := P ^ (Finset.univ.filter (fun e : E_ext => ω2 e = true)).card *
      (1 - P) ^ (Finset.univ.filter (fun e : E_ext => ω2 e = false)).card * q ^ Q_ext.card
    have hwt_fac : ∀ ω1 : Config E₁,
        (regionGraph Λ₂).fkWeight freePartition P q (combine ω1 ω2) =
        c_ext * (regionGraph Λ₁).fkWeight ξ_ext P q ω1 := by
      intro ω1; unfold fkWeight; rw [hcomp_eq ω1, pow_add]
      have hcnt : ∀ b : Bool,
          (Finset.univ.filter fun e : E₂ => combine ω1 ω2 e = b).card =
          (Finset.univ.filter fun e : E₁ => ω1 e = b).card +
          (Finset.univ.filter fun e : E_ext => ω2 e = b).card := fun b => by
        let S1 := (Finset.univ.filter fun e : E₁ => ω1 e = b).image fun e =>
          (⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                    rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd'⟩⟩ : E₂)
        let S2 := (Finset.univ.filter fun e : E_ext => ω2 e = b).image fun e =>
          (⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ : E₂)
        have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun e h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨e1, _, he1⟩
          rcases Finset.mem_image.mp h2 with ⟨e2, _, he2⟩
          exact (Finset.mem_sdiff.mp e2.2).2 (by
            have : e2.1 = e1.1 := congrArg Subtype.val (he2.trans he1.symm); rw [this]; exact e1.2)
        have hunion : Finset.univ.filter (fun e : E₂ => combine ω1 ω2 e = b) = S1 ∪ S2 := by
          ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2, Finset.mem_image]
          by_cases h1 : e.1 ∈ inducedEdges Λ₁
          · constructor
            · intro he; left
              refine ⟨⟨e.1, h1⟩, ?_, Subtype.ext rfl⟩
              change (if h : e.1 ∈ inducedEdges Λ₁ then ω1 ⟨e.1, h⟩ else ω2 ⟨e.1, _⟩) = b at he
              rwa [dite_eq_left h1] at he
            · rintro (⟨e1, he1, hEq⟩ | ⟨e2, _, hEq⟩)
              · change (if h : e.1 ∈ inducedEdges Λ₁ then ω1 ⟨e.1, h⟩ else ω2 ⟨e.1, _⟩) = b
                rw [dite_eq_left h1]
                rwa [show (⟨e.1, h1⟩ : E₁) = e1 from Subtype.ext (congrArg (Subtype.val : E₂ → LatticeEdge d) hEq.symm)]
              · exact ((Finset.mem_sdiff.mp e2.2).2 (by rw [congrArg Subtype.val hEq]; exact h1)).elim
          · constructor
            · intro he; right
              refine ⟨⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h1⟩⟩, ?_, Subtype.ext rfl⟩
              change (if h : e.1 ∈ inducedEdges Λ₁ then ω1 ⟨e.1, h⟩ else ω2 ⟨e.1, _⟩) = b at he
              rwa [dite_eq_right h1] at he
            · rintro (⟨e1, _, hEq⟩ | ⟨e2, he2, hEq⟩)
              · exact (h1 (by rw [← congrArg Subtype.val hEq]; exact e1.2)).elim
              · change (if h : e.1 ∈ inducedEdges Λ₁ then ω1 ⟨e.1, h⟩ else ω2 ⟨e.1, _⟩) = b
                rw [dite_eq_right h1]
                rwa [show (⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h1⟩⟩ : E_ext) = e2 from Subtype.ext (congrArg (Subtype.val : E₂ → LatticeEdge d) hEq.symm)]
        rw [hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun (a b' : E₁) h => Subtype.ext (congrArg (Subtype.val : E₂ → LatticeEdge d) h)),
          Finset.card_image_of_injective _ (fun (a b' : E_ext) h => Subtype.ext (congrArg (Subtype.val : E₂ → LatticeEdge d) h))]
      unfold openCount closedCount; rw [hcnt true, hcnt false, pow_add, pow_add]; dsimp only [c_ext]; ring
    have hZ2_pos : 0 < (regionGraph Λ₂).fkZ freePartition P q := (regionGraph Λ₂).fkZ_pos _ hP0 hP1 hq0
    have hZ1_pos : 0 < (regionGraph Λ₁).fkZ ξ_ext P q := (regionGraph Λ₁).fkZ_pos _ hP0 hP1 hq0
    have hnum_eq : (∑ ω1 : Config E₁, if A ω1 then (regionGraph Λ₂).fkProb freePartition P q (combine ω1 ω2) else 0) =
        (c_ext * (regionGraph Λ₁).fkZ ξ_ext P q / (regionGraph Λ₂).fkZ freePartition P q) *
        (regionGraph Λ₁).fkEventProb ξ_ext P q A := by
      unfold fkProb fkEventProb; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω1 _ => ?_
      rw [hwt_fac ω1]; by_cases hA : A ω1
      · rw [ite_eq_left hA, ite_eq_left hA]; dsimp only [fkProb]; field_simp [hZ1_pos.ne', hZ2_pos.ne']
      · rw [ite_eq_right hA, ite_eq_right hA]; ring
    have hden_eq : (∑ ω1 : Config E₁, (regionGraph Λ₂).fkProb freePartition P q (combine ω1 ω2)) =
        c_ext * (regionGraph Λ₁).fkZ ξ_ext P q / (regionGraph Λ₂).fkZ freePartition P q := by
      unfold fkProb fkZ; simp_rw [hwt_fac, ← Finset.sum_div, ← Finset.mul_sum]; ring
    rw [hnum_eq, hden_eq, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hA_bd ξ_ext hξ_le) (div_nonneg (mul_nonneg (by positivity) hZ1_pos.le) hZ2_pos.le)
  have hsum_eq : ∀ (Q : Config E₂ → Prop),
      (regionGraph Λ₂).fkEventProb freePartition P q Q =
      ∑ ω2 : Config E_ext, ∑ ω1 : Config E₁, if Q (combine ω1 ω2) then (regionGraph Λ₂).fkProb freePartition P q (combine ω1 ω2) else 0 := by
    intro Q; unfold fkEventProb; rw [← Equiv.sum_comp splitCfg.symm, Fintype.sum_prod_type_right]
  rw [hsum_eq (fun ω => A (resRegionCfg hsub ω) ∧ B ω), hsum_eq B, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω2 _ => ?_
  have hB_const : ∀ ω1 : Config E₁, B (combine ω1 ω2) ↔ B (combine (fun _ => false) ω2) := fun ω1 =>
    hB_ext _ _ fun e he => by dsimp only [combine, splitCfg]; simp [he]
  by_cases hB : B (combine (fun _ => false) ω2)
  · have h1 : (∑ ω1 : Config E₁, if A (resRegionCfg hsub (combine ω1 ω2)) ∧ B (combine ω1 ω2)
          then (regionGraph Λ₂).fkProb freePartition P q (combine ω1 ω2) else 0) =
        ∑ ω1 : Config E₁, if A ω1 then (regionGraph Λ₂).fkProb freePartition P q (combine ω1 ω2) else 0 :=
      Finset.sum_congr rfl fun ω1 _ => by
        have hr : resRegionCfg hsub (combine ω1 ω2) = ω1 := by
          funext e; change (if h : e.1 ∈ inducedEdges Λ₁ then ω1 ⟨e.1, h⟩ else ω2 ⟨e.1, _⟩) = ω1 e
          rw [dite_eq_left e.2]
        rw [hr]; by_cases hA : A ω1 <;> simp [hA, (hB_const ω1).mpr hB]
    have h2 : (∑ ω1 : Config E₁, if B (combine ω1 ω2) then (regionGraph Λ₂).fkProb freePartition P q (combine ω1 ω2) else 0) =
        ∑ ω1 : Config E₁, (regionGraph Λ₂).fkProb freePartition P q (combine ω1 ω2) :=
      Finset.sum_congr rfl fun ω1 _ => by rw [ite_eq_left ((hB_const ω1).mpr hB)]
    rw [h2]; exact (le_of_eq (by convert h1)).trans (hcond ω2)
  · have h1 : (∑ ω1 : Config E₁, if A (resRegionCfg hsub (combine ω1 ω2)) ∧ B (combine ω1 ω2)
          then (regionGraph Λ₂).fkProb freePartition P q (combine ω1 ω2) else 0) = 0 :=
      Finset.sum_eq_zero fun ω1 _ => ite_eq_right (fun h => hB ((hB_const ω1).mp h.2))
    have h2 : (∑ ω1 : Config E₁, if B (combine ω1 ω2) then (regionGraph Λ₂).fkProb freePartition P q (combine ω1 ω2) else 0) = 0 :=
      Finset.sum_eq_zero fun ω1 _ => ite_eq_right (mt (hB_const ω1).mp hB)
    exact (le_of_eq (by convert h1)).trans (by rw [h2, mul_zero])

/-! ### 3. §6.1 Good-square slab connectivity -/

private lemma Box_subset_Slab {d L N m : ℕ} (hmL : m ≤ L) (hmN : m ≤ N) :
    Box d m ⊆ Slab d L N := by
  intro x hx; rw [mem_Box_iff] at hx; rw [mem_Slab_iff]
  exact ⟨fun i _ => ⟨by linarith [(hx i).1, show (m : ℤ) ≤ L by exact_mod_cast hmL],
      by linarith [(hx i).2, show (m : ℤ) ≤ L by exact_mod_cast hmL]⟩,
    fun i _ => ⟨by linarith [(hx i).1, show (m : ℤ) ≤ N by exact_mod_cast hmN],
      by linarith [(hx i).2, show (m : ℤ) ≤ N by exact_mod_cast hmN]⟩⟩

set_option maxHeartbeats 2400000 in
/-- **§6.1 Good-square slab theorem**:
given `m, U, R : ℕ` (`3 ≤ d`, `40 * R + 40 ≤ m`, `m + R ≤ U`, `U ≥ 4 * m`), `κ ∈ [0.7, 1]`,
`0 < θ`, `0 < P < 1`, `1 ≤ q`, and `δ > 0` with `128 * δ^{1/169} ≤ 1 / 40`:
if under free `B_{2U}` at `P`, `¬ G_m(κ)` has probability `≤ δ₁`, and `capErr(m, R, θ) ≤ δ₂`,
with `|B_U| * (δ₁ + δ₂) ≤ δ`, then there exists `c_slab > 0` (independent of `N'` and `x`!)
such that for ALL `N' ≥ 1` and ALL `x ∈ S(4U, N')`,
`c_slab ≤ φ^0_{S(4U, N'), P, q}(0 ↔ x)`. -/
theorem good_square_slab_conn {d m U R : ℕ} {κ θ P q δ δ₁ δ₂ : ℝ}
    (hd : 3 ≤ d) (hR_m : 40 * R + 40 ≤ m) (hm_U : 4 * m ≤ U)
    (hκ_lo : (7 / 10 : ℝ) ≤ κ) (hθ : 0 < θ)
    (hP0 : 0 < P) (hP1 : P < 1) (hq : 1 ≤ q)
    (hδ0 : 0 < δ) (hδ_small : 128 * δ ^ ((1 : ℝ) / 169) ≤ 1 / 40)
    (hR_arm : wiredArmProb d R P q ≤ (105 / 100 : ℝ) * θ)
    (hfree_G : (regionGraph (Box d (2 * U))).fkEventProb freePartition P q
      (fun ω => ¬ seedEvent m κ θ (Box_subset_Box_lat (by omega)) ω) ≤ δ₁)
    (hcap_bd :
      let c_kl : ℝ := (11 / 10 : ℝ) * θ * Real.log ((11 / 10 : ℝ) / (105 / 100 : ℝ)) - (5 / 100 : ℝ) * θ
      let s_res : ℕ := 2 * R + 3
      let m_min : ℕ := m / (20 * s_res)
      ((Box d m).card : ℝ) * ((m + 1 : ℕ) : ℝ) * ((s_res : ℝ) ^ d) *
        Real.exp (-((max m_min 2 - 2 : ℕ) : ℝ) ^ d * c_kl) ≤ δ₂)
    (hδ_tot : ((Box d U).card : ℝ) * (δ₁ + δ₂) ≤ δ) :
    ∃ c_slab : ℝ, 0 < c_slab ∧
      ∀ (N' : ℕ), 1 ≤ N' → ∀ x ∈ Slab d (4 * U) N',
        c_slab ≤ slabFreeConnProb d (4 * U) N' P q x := by
  classical
  have hd_pos : 0 < d := by omega
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let p_min : ℝ := P / (P + q * (1 - P))
  have hpmin_pos : 0 < p_min := div_pos hP0 (by positivity)
  have hpmin_le1 : p_min ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith [hq, sub_pos.mpr hP1])
  let K_path : ℕ := 2 * d * (2 * m + 1) ^ d + 4 * d * U
  refine ⟨(1 / 4 : ℝ) * p_min ^ K_path, by positivity, fun N' hN' x hx => ?_⟩
  unfold slabFreeConnProb; rw [dif_pos hx]
  -- Case 1: small height `N' < 4 * U` — open a straight path from `0` to `x`.
  by_cases hsmall : N' < 4 * U
  · obtain ⟨F, hF_card, hF_conn⟩ := exists_slab_path_edges (zero_mem_Slab d (4 * U) N') hx
    have hF_le : F.card ≤ K_path := by
      have hx_m := mem_Slab_iff.mp hx
      have hsum : ∑ j : Fin d, (x j - (0 : Site d) j).natAbs ≤ d * (4 * U) := by
        calc _ ≤ ∑ _j : Fin d, (4 * U) := Finset.sum_le_sum fun j _ => by
              simp only [Pi.zero_apply, sub_zero]; by_cases hj : j.val < d - 2
              · have := hx_m.1 j hj; omega
              · have := hx_m.2 j (Nat.le_of_not_lt hj); omega
          _ = d * (4 * U) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hK_eq : d * (4 * U) = 4 * d * U := by ring
      dsimp only [K_path]; omega
    have hfe := fkEventProb_open_finset_ge (regionGraph (Slab d (4 * U) N')) freePartition hP0 hP1 hq F
    have hpow := pow_le_pow_of_le_one hpmin_pos.le hpmin_le1 hF_le
    have hmono : (regionGraph (Slab d (4 * U) N')).fkEventProb freePartition P q (fun ω => ∀ e ∈ F, ω e = true) ≤
        (regionGraph (Slab d (4 * U) N')).fkEventProb freePartition P q
          (fun ω => (regionGraph (Slab d (4 * U) N')).connRel freePartition ω ⟨0, zero_mem_Slab d (4 * U) N'⟩ ⟨x, hx⟩) := by
      unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h : ∀ e ∈ F, ω e = true
      · rw [ite_eq_left h, ite_eq_left (hF_conn ω h)]
      · rw [ite_eq_right h]; split_ifs
        · exact (regionGraph _).fkProb_nonneg _ hP0.le hP1.le hq0 ω
        · exact le_rfl
    have hhalf : (1 / 4 : ℝ) * p_min ^ K_path ≤ p_min ^ K_path := by linarith [pow_nonneg hpmin_pos.le K_path]
    exact hhalf.trans (hpow.trans (hfe.trans hmono))
  -- Case 2: tall slab `N' ≥ 4 * U` — run the §6.1 good-square theorem!
  push Not at hsmall
  let J : ℕ := (N' - 3 * U) / U
  have hJU : 3 * U + J * U ≤ N' := by
    have h1 := Nat.mul_div_le (N' - 3 * U) U
    rw [mul_comm] at h1; dsimp only [J]; omega
  let i1 : Fin d := ⟨d - 2, by omega⟩
  let i2 : Fin d := ⟨d - 1, by omega⟩
  have hi12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp only [i1, i2] at this; omega
  let ctr₂ (p : ℤ × ℤ) : Site d := fun j =>
    if j = i1 then (U : ℤ) * p.1 else if j = i2 then (U : ℤ) * p.2 else 0
  have hbox3_in_slab : ∀ p ∈ sqGrid J, translateRegion (ctr₂ p) (Box d (3 * U)) ⊆ Slab d (4 * U) N' := by
    intro p hp w hw
    have hp_m := Finset.mem_product.mp hp
    have hp1 := Finset.mem_Icc.mp hp_m.1; have hp2 := Finset.mem_Icc.mp hp_m.2
    have hw_m := mem_Box_iff.mp (mem_translateRegion_iff.mp hw)
    rw [mem_Slab_iff]; constructor
    · intro j hj
      have hne1 : j ≠ i1 := fun h => by subst h; dsimp only [i1] at hj; omega
      have hne2 : j ≠ i2 := fun h => by subst h; dsimp only [i2] at hj; omega
      have := hw_m j; simp only [ctr₂, hne1, hne2, ↓reduceIte, Pi.sub_apply, sub_zero] at this
      constructor <;> omega
    · intro j hj
      have heq : j = i1 ∨ j = i2 := by
        by_cases h1 : j.val = d - 2
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Fin.ext (by have := j.isLt; dsimp only [i2]; omega))
      have hJUz : 3 * (U : ℤ) + (J : ℤ) * (U : ℤ) ≤ (N' : ℤ) := by exact_mod_cast hJU
      have hUz : (0 : ℤ) ≤ (U : ℤ) := Int.natCast_nonneg U
      have := hw_m j; rcases heq with rfl | rfl
      · simp only [ctr₂, ↓reduceIte, Pi.sub_apply] at this; push_cast at this
        have hlo1 : -((J : ℤ) * (U : ℤ)) ≤ (U : ℤ) * p.1 := by nlinarith [hp1.1, hUz]
        have hhi1 : (U : ℤ) * p.1 ≤ (J : ℤ) * (U : ℤ) := by nlinarith [hp1.2, hUz]
        constructor <;> linarith [this.1, this.2, hlo1, hhi1, hJUz]
      · simp only [ctr₂, hi12.symm, ↓reduceIte, Pi.sub_apply] at this; push_cast at this
        have hlo2 : -((J : ℤ) * (U : ℤ)) ≤ (U : ℤ) * p.2 := by nlinarith [hp2.1, hUz]
        have hhi2 : (U : ℤ) * p.2 ≤ (J : ℤ) * (U : ℤ) := by nlinarith [hp2.2, hUz]
        constructor <;> linarith [this.1, this.2, hlo2, hhi2, hJUz]
  have hU_mR_sub : ∀ p ∈ sqGrid J, ∀ w ∈ translateRegion (ctr₂ p) (Box d U),
      translateRegion w (Box d (2 * U)) ⊆ translateRegion (ctr₂ p) (Box d (3 * U)) := by
    intro p _ w hw y hy
    rw [mem_translateRegion_iff, mem_Box_iff] at hw hy ⊢; intro j
    have a := hw j; have b := hy j; simp only [Pi.sub_apply] at a b ⊢; constructor <;> omega
  let Λ_S := Slab d (4 * U) N'
  let badSq (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ_S}) (p : ℤ × ℤ) : Prop :=
    ∃ (hp : p ∈ sqGrid J) (w : Site d) (hw : w ∈ translateRegion (ctr₂ p) (Box d U)),
      let hsub_m : translateRegion w (Box d m) ⊆ Λ_S :=
        (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hU_mR_sub p hp w hw).trans (hbox3_in_slab p hp))
      let hsub_mR : translateRegion w (Box d (m + R)) ⊆ Λ_S :=
        (translateBox_sub_translateBox (fun _ => by simp; omega)).trans ((hU_mR_sub p hp w hw).trans (hbox3_in_slab p hp))
      ¬ (seedEventAt m κ θ w hsub_m ω ∧ armCapEventAt m R θ w hsub_mR ω)
  -- Per-box conditional bad probability `≤ δ` for any `p ∈ sqGrid J` and any `ξ_ext ≤ wiredPartition (ctr₂ p + B_{3U})`.
  have hbad_single : ∀ (p : ℤ × ℤ) (hp : p ∈ sqGrid J),
      ∀ (ξ_ext : Setoid {w : Site d // w ∈ translateRegion (ctr₂ p) (Box d (3 * U))}),
        ξ_ext ≤ wiredPartition (translateRegion (ctr₂ p) (Box d (3 * U))) →
        (regionGraph (translateRegion (ctr₂ p) (Box d (3 * U)))).fkEventProb ξ_ext P q
          (fun ω => ∃ (w : Site d) (hw : w ∈ translateRegion (ctr₂ p) (Box d U)),
            ¬ (seedEventAt m κ θ w ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
                  (hU_mR_sub p hp w hw)) ω ∧
               armCapEventAt m R θ w ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
                  (hU_mR_sub p hp w hw)) ω)) ≤ δ := by
    intro p hp ξ_ext hξ_le
    let B3 := translateRegion (ctr₂ p) (Box d (3 * U))
    let BU := translateRegion (ctr₂ p) (Box d U)
    have hper_w : ∀ (w : Site d) (hw : w ∈ BU),
        (regionGraph B3).fkEventProb ξ_ext P q (fun ω =>
          ¬ (seedEventAt m κ θ w ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
                (hU_mR_sub p hp w hw)) ω ∧
             armCapEventAt m R θ w ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
                (hU_mR_sub p hp w hw)) ω)) ≤ δ₁ + δ₂ := by
      intro w hw
      have hw2U : translateRegion w (Box d (2 * U)) ⊆ B3 := hU_mR_sub p hp w hw
      have hw_m : translateRegion w (Box d m) ⊆ B3 := (translateBox_sub_translateBox (fun _ => by simp; omega)).trans hw2U
      have hw_mR : translateRegion w (Box d (m + R)) ⊆ B3 := (translateBox_sub_translateBox (fun _ => by simp; omega)).trans hw2U
      -- Seed failure bound: `freePartition ≤ ξ_ext` and enlarge `w + B_{2U} ⊆ B3`.
      have hG_bd : (regionGraph B3).fkEventProb ξ_ext P q (fun ω => ¬ seedEventAt m κ θ w hw_m ω) ≤ δ₁ := by
        have h1 : (regionGraph (translateRegion w (Box d (2 * U)))).fkEventProb freePartition P q
              (seedEventAt m κ θ w (translateBox_sub_translateBox (fun _ => by simp; omega))) ≤
            (regionGraph B3).fkEventProb ξ_ext P q (seedEventAt m κ θ w hw_m) := by
          have := region_free_le_region_prob hw2U ξ_ext hP0 hP1 hq
            (seedEventAt m κ θ w (translateBox_sub_translateBox (fun _ => by simp; omega)))
            (seedEventAt_inc _)
          exact this
        have htr : (regionGraph (translateRegion w (Box d (2 * U)))).fkEventProb freePartition P q
              (fun ω => ¬ seedEventAt m κ θ w (translateBox_sub_translateBox (fun _ => by simp; omega)) ω) =
            (regionGraph (Box d (2 * U))).fkEventProb freePartition P q
              (fun ω => ¬ seedEvent m κ θ (Box_subset_Box_lat (by omega)) ω) := by
          let iso := regionTranslateIso w (Box d (2 * U)) false
          have heq := iso.fkEventProb_eq P q (fun ω => ¬ seedEventAt m κ θ w (translateBox_sub_translateBox (fun _ => by simp; omega)) ω)
          simp only [iso, Bool.false_eq_true, ↓reduceIte] at heq; rw [heq]; unfold fkEventProb
          refine Finset.sum_congr rfl fun ω _ => ?_
          let isoM := regionTranslateIso w (Box d m) false
          have hiff : seedEvent m κ θ (Box_subset_Box_lat (by omega)) ω ↔
              seedEventAt m κ θ w (translateBox_sub_translateBox (fun _ => by simp; omega)) (iso.pushCfg ω) := by
            constructor
            · rintro ⟨root, hroot⟩
              refine ⟨isoM.vertEquiv root, fun c r htb => ?_⟩
              have hcard_eq : (translateRegion c (Box d r)).card = (translateRegion (c - w) (Box d r)).card := by
                rw [card_translateRegion, card_translateRegion]
              rw [hcard_eq]; refine (hroot (c - w) r htb).trans_eq ?_
              congr 1; apply Finset.card_bij (fun y _ => w + y)
              · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyb, hym, hcr⟩
                refine Finset.mem_filter.mpr ⟨mem_translateRegion_iff.mpr (by
                  rw [mem_translateRegion_iff] at hyb
                  rwa [show w + y - c = y - (c - w) by abel]),
                  mem_translateRegion_iff.mpr (by simpa using hym), ?_⟩
                exact (isoM.connRel_iff _ root ⟨y, hym⟩).mp hcr
              · intro a _ b _ h; exact add_left_cancel h
              · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyb, hym, hcr⟩
                refine ⟨y - w, Finset.mem_filter.mpr ⟨mem_translateRegion_iff.mpr (by rw [mem_translateRegion_iff] at hyb; simpa [sub_sub] using hyb),
                  mem_translateRegion_iff.mp hym, ?_⟩, by abel⟩
                have hdst : isoM.vertEquiv ⟨y - w, mem_translateRegion_iff.mp hym⟩ = ⟨y, hym⟩ :=
                  Subtype.ext (by change w + (y - w) = y; abel)
                rw [← hdst] at hcr; exact (isoM.connRel_iff _ root _).mpr hcr
            · rintro ⟨root, hroot⟩
              refine ⟨isoM.vertEquiv.symm root, fun c r htb => ?_⟩
              have hcard_eq : (translateRegion c (Box d r)).card = (translateRegion (w + c) (Box d r)).card := by
                rw [card_translateRegion, card_translateRegion]
              rw [hcard_eq]; refine (hroot (w + c) r (by simpa using htb)).trans_eq ?_
              congr 1; apply Finset.card_bij (fun y _ => y - w)
              · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyb, hym, hcr⟩
                refine Finset.mem_filter.mpr ⟨mem_translateRegion_iff.mpr (by
                  rw [mem_translateRegion_iff] at hyb
                  rwa [show y - w - c = y - (w + c) by abel]),
                  mem_translateRegion_iff.mp hym, ?_⟩
                have hsrc : isoM.vertEquiv (isoM.vertEquiv.symm root) = root := isoM.vertEquiv.apply_symm_apply root
                have hdst : isoM.vertEquiv ⟨y - w, mem_translateRegion_iff.mp hym⟩ = ⟨y, hym⟩ :=
                  Subtype.ext (by change w + (y - w) = y; abel)
                rw [← hsrc, ← hdst] at hcr; exact (isoM.connRel_iff _ _ _).mpr hcr
              · intro a _ b _ h; exact sub_left_inj.mp h
              · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyb, hym, hcr⟩
                refine ⟨w + y, Finset.mem_filter.mpr ⟨mem_translateRegion_iff.mpr (by rw [mem_translateRegion_iff] at hyb; simpa [sub_sub] using hyb),
                  mem_translateRegion_iff.mpr (by simpa using hym), ?_⟩, by abel⟩
                have hsrc : isoM.vertEquiv (isoM.vertEquiv.symm root) = root := isoM.vertEquiv.apply_symm_apply root
                have := (isoM.connRel_iff _ (isoM.vertEquiv.symm root) ⟨y, hym⟩).mp hcr
                rwa [hsrc] at this
          dsimp only; by_cases h : ¬ seedEvent m κ θ (Box_subset_Box_lat (by omega)) ω
          · rw [ite_eq_left h, ite_eq_left (mt hiff.mpr h)]
          · rw [ite_eq_right h, ite_eq_right (mt (mt hiff.mp) h)]
        have hc1 : (regionGraph B3).fkEventProb ξ_ext P q (seedEventAt m κ θ w hw_m) +
            (regionGraph B3).fkEventProb ξ_ext P q (fun ω => ¬ seedEventAt m κ θ w hw_m ω) = 1 := by
          unfold fkEventProb; rw [← Finset.sum_add_distrib, ← (regionGraph B3).sum_fkProb_eq_one ξ_ext hP0.le hP1.le hq0]
          exact Finset.sum_congr rfl fun ω _ => by by_cases h : seedEventAt m κ θ w hw_m ω <;> simp [h]
        have hc2 : (regionGraph (translateRegion w (Box d (2 * U)))).fkEventProb freePartition P q
              (seedEventAt m κ θ w (translateBox_sub_translateBox (fun _ => by simp; omega))) +
            (regionGraph (translateRegion w (Box d (2 * U)))).fkEventProb freePartition P q
              (fun ω => ¬ seedEventAt m κ θ w (translateBox_sub_translateBox (fun _ => by simp; omega)) ω) = 1 := by
          unfold fkEventProb; rw [← Finset.sum_add_distrib, ← (regionGraph (translateRegion w (Box d (2 * U)))).sum_fkProb_eq_one freePartition hP0.le hP1.le hq0]
          exact Finset.sum_congr rfl fun ω _ => by
            dsimp only
            by_cases h : seedEventAt m κ θ w (translateBox_sub_translateBox (fun _ => by simp; omega)) ω
            · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), add_zero]
            · rw [ite_eq_right h, ite_eq_left h, zero_add]
        linarith [h1, htr, hc1, hc2, hfree_G]
      -- Arm-cap failure bound via `fk_arm_cap_bound_at`.
      have hM_bd : (regionGraph B3).fkEventProb ξ_ext P q (fun ω => ¬ armCapEventAt m R θ w hw_mR ω) ≤ δ₂ :=
        (fk_arm_cap_bound_at hd_pos hθ hP0 le_rfl hP1 hq hR_arm w hw_mR ξ_ext
          (fun y hy a b hr => by
            rcases hξ_le hr with rfl | ⟨ha, hb⟩
            · exact Or.inl rfl
            · right
              have hnot : ∀ u : Site d, u ∈ innerBoundary B3 →
                  u ∉ translateRegion y (Box d R) \ innerBoundary (translateRegion y (Box d R)) := by
                intro u hub hmem; rcases Finset.mem_sdiff.mp hmem with ⟨hur, _⟩
                rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff] at hub
                obtain ⟨_, j, hj | hj⟩ := hub
                · have h1 := mem_Box_iff.mp (mem_translateRegion_iff.mp hw) j
                  have h2 := mem_Box_iff.mp (mem_translateRegion_iff.mp hy) j
                  have h3 := mem_Box_iff.mp (mem_translateRegion_iff.mp hur) j
                  simp only [Pi.sub_apply] at *; omega
                · have h1 := mem_Box_iff.mp (mem_translateRegion_iff.mp hw) j
                  have h2 := mem_Box_iff.mp (mem_translateRegion_iff.mp hy) j
                  have h3 := mem_Box_iff.mp (mem_translateRegion_iff.mp hur) j
                  simp only [Pi.sub_apply] at *; omega
              exact ⟨hnot a.1 ha, hnot b.1 hb⟩)).trans hcap_bd
      have hsub : (regionGraph B3).fkEventProb ξ_ext P q (fun ω =>
            ¬ (seedEventAt m κ θ w hw_m ω ∧ armCapEventAt m R θ w hw_mR ω)) ≤
          (regionGraph B3).fkEventProb ξ_ext P q (fun ω => ¬ seedEventAt m κ θ w hw_m ω) +
          (regionGraph B3).fkEventProb ξ_ext P q (fun ω => ¬ armCapEventAt m R θ w hw_mR ω) := by
        unfold fkEventProb; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ω _ => ?_
        have hnn := (regionGraph B3).fkProb_nonneg ξ_ext hP0.le hP1.le hq0 ω
        by_cases h1 : seedEventAt m κ θ w hw_m ω <;> by_cases h2 : armCapEventAt m R θ w hw_mR ω <;> simp [h1, h2] <;> linarith
      linarith [hsub, hG_bd, hM_bd]
    have hsub_u : (regionGraph B3).fkEventProb ξ_ext P q
          (fun ω => ∃ (w : Site d) (hw : w ∈ BU),
            ¬ (seedEventAt m κ θ w ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
                  (hU_mR_sub p hp w hw)) ω ∧
               armCapEventAt m R θ w ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
                  (hU_mR_sub p hp w hw)) ω)) ≤
        (regionGraph B3).fkEventProb ξ_ext P q
          (fun ω => ∃ a ∈ BU.attach,
            ¬ (seedEventAt m κ θ a.1 ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
                  (hU_mR_sub p hp a.1 a.2)) ω ∧
               armCapEventAt m R θ a.1 ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
                  (hU_mR_sub p hp a.1 a.2)) ω)) := by
      unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
      have hiff : (∃ (w : Site d) (hw : w ∈ BU),
            ¬ (seedEventAt m κ θ w ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
                  (hU_mR_sub p hp w hw)) ω ∧
               armCapEventAt m R θ w ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
                  (hU_mR_sub p hp w hw)) ω)) ↔
          (∃ a ∈ BU.attach,
            ¬ (seedEventAt m κ θ a.1 ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
                  (hU_mR_sub p hp a.1 a.2)) ω ∧
               armCapEventAt m R θ a.1 ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
                  (hU_mR_sub p hp a.1 a.2)) ω)) :=
        ⟨fun ⟨w, hw, hn⟩ => ⟨⟨w, hw⟩, Finset.mem_attach _ _, hn⟩, fun ⟨a, _, hn⟩ => ⟨a.1, a.2, hn⟩⟩
      by_cases h : ∃ (w : Site d) (hw : w ∈ BU),
            ¬ (seedEventAt m κ θ w ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
                  (hU_mR_sub p hp w hw)) ω ∧
               armCapEventAt m R θ w ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
                  (hU_mR_sub p hp w hw)) ω)
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
    refine hsub_u.trans ((fkEventProb_finset_union_le (regionGraph B3) ξ_ext hP0.le hP1.le hq0 BU.attach
      (fun a ω => ¬ (seedEventAt m κ θ a.1 ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
          (hU_mR_sub p hp a.1 a.2)) ω ∧
        armCapEventAt m R θ a.1 ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans
          (hU_mR_sub p hp a.1 a.2)) ω))).trans ?_)
    calc _ ≤ ∑ _a ∈ BU.attach, (δ₁ + δ₂) := Finset.sum_le_sum fun a _ => hper_w a.1 a.2
      _ = ((Box d U).card : ℝ) * (δ₁ + δ₂) := by rw [Finset.sum_const, Finset.card_attach, card_translateRegion, nsmul_eq_mul]
      _ ≤ δ := hδ_tot
  -- Greedy distance-7 thinning gives `P(∀ s ∈ S, badSq s) ≤ δ^(|S| / 169)` for every `S ⊆ sqGrid J`.
  have hbad_prod : ∀ S : Finset (ℤ × ℤ), S ⊆ sqGrid J →
      (regionGraph Λ_S).fkEventProb freePartition P q (fun ω => ∀ s ∈ S, badSq ω s) ≤
      δ ^ ((S.card : ℝ) / 169) := by
    intro S hS
    -- Greedily extract `S' ⊆ S` with pairwise `ℓ^∞` distance `≥ 7` and `S.card ≤ 169 * S'.card`.
    have hex_thin : ∀ (T : Finset (ℤ × ℤ)), ∃ T' ⊆ T,
        (∀ a ∈ T', ∀ b ∈ T', a ≠ b → 7 ≤ max (a.1 - b.1).natAbs (a.2 - b.2).natAbs) ∧
        T.card ≤ 169 * T'.card := by
      intro T; induction hn : T.card using Nat.strong_induction_on generalizing T with
      | ind n ih =>
        by_cases hemp : T = ∅
        · subst hemp; exact ⟨∅, Finset.Subset.refl _, fun _ h => (Finset.notMem_empty _ h).elim, by simp [← hn]⟩
        · obtain ⟨p, hp⟩ := Finset.ne_empty_iff_nonempty.mp hemp
          let ball7 : Finset (ℤ × ℤ) := Finset.Icc (p.1 - 6) (p.1 + 6) ×ˢ Finset.Icc (p.2 - 6) (p.2 + 6)
          let T_rem := T \ ball7
          have hball_card : ball7.card = 169 := by
            simp only [ball7, Finset.card_product, Int.card_Icc]
            have h1 : (p.1 + 6 + 1 - (p.1 - 6)).toNat = 13 := by omega
            have h2 : (p.2 + 6 + 1 - (p.2 - 6)).toNat = 13 := by omega
            rw [h1, h2]
          have hlt : T_rem.card < n := by
            rw [← hn]; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩)
            have : p ∈ T_rem := heq.symm ▸ hp
            exact (Finset.mem_sdiff.mp this).2 (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
          obtain ⟨T', hT'_sub, hT'_sep, hT'_card⟩ := ih T_rem.card hlt T_rem rfl
          refine ⟨insert p T', Finset.insert_subset hp (hT'_sub.trans Finset.sdiff_subset), ?_, ?_⟩
          · intro a ha b hb hne
            rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact (hne rfl).elim
            · have hnb := (Finset.mem_sdiff.mp (hT'_sub hb')).2
              by_contra hlt'; push Not at hlt'
              exact hnb (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
            · have hna := (Finset.mem_sdiff.mp (hT'_sub ha')).2
              by_contra hlt'; push Not at hlt'
              exact hna (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
            · exact hT'_sep a ha' b hb' hne
          · have hsplit : T.card ≤ T_rem.card + ball7.card := by
              have : T ⊆ T_rem ∪ ball7 := fun q hq => by
                by_cases hb : q ∈ ball7 <;> [exact Finset.mem_union_right _ hb; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hb⟩)]
              exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
            rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.mp (hT'_sub h)).2
              (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩))]
            omega
    obtain ⟨S', hS'_sub, hS'_sep, hS'_card⟩ := hex_thin S
    have hδ_le1 : δ ≤ 1 := by
      have hrp_nn : 0 ≤ δ ^ ((1 : ℝ) / 169) := Real.rpow_nonneg hδ0.le _
      by_contra hgt; push Not at hgt
      have h1 : (1 : ℝ) < δ ^ ((1 : ℝ) / 169) := Real.one_lt_rpow hgt (by norm_num)
      linarith [hδ_small]
    have hind : ∀ T : Finset (ℤ × ℤ), T ⊆ S' →
        (regionGraph Λ_S).fkEventProb freePartition P q (fun ω => ∀ s ∈ T, badSq ω s) ≤ δ ^ T.card := by
      intro T; induction T using Finset.induction_on with
      | empty =>
        intro _; simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.card_empty, pow_zero]
        unfold fkEventProb; simp [(regionGraph Λ_S).sum_fkProb_eq_one freePartition hP0.le hP1.le hq0]
      | @insert p T' hp ih =>
        intro hT
        have hp_sq : p ∈ sqGrid J := hS (hS'_sub (hT (Finset.mem_insert_self p T')))
        have hB3_sub : translateRegion (ctr₂ p) (Box d (3 * U)) ⊆ Λ_S := hbox3_in_slab p hp_sq
        have hseed_res : ∀ {A B : Finset (Site d)} (hAB : A ⊆ B) (w : Site d)
            (hwA : translateRegion w (Box d m) ⊆ A) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges B}),
            seedEventAt m κ θ w hwA (resRegionCfg hAB ω) ↔ seedEventAt m κ θ w (hwA.trans hAB) ω := by
          intro A B hAB w hwA ω; rfl
        have harm_res : ∀ {A B : Finset (Site d)} (hAB : A ⊆ B) (w : Site d)
            (hwA : translateRegion w (Box d (m + R)) ⊆ A) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges B}),
            armCapEventAt m R θ w hwA (resRegionCfg hAB ω) ↔ armCapEventAt m R θ w (hwA.trans hAB) ω := by
          intro A B hAB w hwA ω
          have hpt : ∀ (c : Site d) (r : ℕ) (_htb : isTestBall m (c - w) r) (x : Site d),
              x ∈ translateRegion c (Box d r) →
              ((∃ hx : translateRegion x (Box d R) ⊆ A, hasArmR R x hx (resRegionCfg hAB ω)) ↔
               (∃ hx : translateRegion x (Box d R) ⊆ B, hasArmR R x hx ω)) := by
            intro c r htb x hx
            have hxA : translateRegion x (Box d R) ⊆ A := fun z hz => hwA (by
              have hcx_mem : x - w ∈ translateRegion (c - w) (Box d r) := by
                rw [mem_translateRegion_iff] at hx ⊢
                convert hx using 1; abel
              have hcx := htb.2.2 hcx_mem
              rw [mem_translateRegion_iff, mem_Box_iff] at hz ⊢
              have hcx' := mem_Box_iff.mp hcx
              intro i; have := hz i; have := hcx' i; simp only [Pi.sub_apply] at *; constructor <;> omega)
            constructor
            · rintro ⟨hx', ha⟩; exact ⟨hx'.trans hAB, ha⟩
            · rintro ⟨hx', ha⟩; exact ⟨hxA, ha⟩
          constructor <;> intro h c r htb <;> refine le_trans ?_ (h c r htb) <;> apply le_of_eq <;> congr 1 <;>
            exact congrArg Finset.card (Finset.ext fun x => by
              simp only [Finset.mem_filter, decide_eq_true_eq]
              exact and_congr_right fun hx => by
                first | exact hpt c r htb x hx | exact (hpt c r htb x hx).symm)
        let Ap (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (translateRegion (ctr₂ p) (Box d (3 * U)))}) : Prop :=
          ∃ (w : Site d) (hw : w ∈ translateRegion (ctr₂ p) (Box d U)),
            ¬ (seedEventAt m κ θ w ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hU_mR_sub p hp_sq w hw)) ω ∧
               armCapEventAt m R θ w ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hU_mR_sub p hp_sq w hw)) ω)
        have hB_ext : ∀ ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ inducedEdges Λ_S},
            (∀ e, e.1 ∉ inducedEdges (translateRegion (ctr₂ p) (Box d (3 * U))) → ω₁ e = ω₂ e) →
            ((∀ s ∈ T', badSq ω₁ s) ↔ (∀ s ∈ T', badSq ω₂ s)) := by
          intro ω₁ ω₂ heq
          have hsame : ∀ s ∈ T', badSq ω₁ s ↔ badSq ω₂ s := fun s hs => by
            have hs_sq := hS (hS'_sub (hT (Finset.mem_insert_of_mem hs)))
            have hdisj : ∀ e : LatticeEdge d, e ∈ inducedEdges (translateRegion (ctr₂ s) (Box d (3 * U))) →
                e ∉ inducedEdges (translateRegion (ctr₂ p) (Box d (3 * U))) := by
              intro e he1 he2
              have hsep := hS'_sep p (hT (Finset.mem_insert_self p T')) s (hT (Finset.mem_insert_of_mem hs))
                (fun h => hp (h ▸ hs))
              have a := mem_Box_iff.mp (mem_translateRegion_iff.mp (Finset.mem_product.mp (Finset.mem_filter.mp he1).1).1)
              have b := mem_Box_iff.mp (mem_translateRegion_iff.mp (Finset.mem_product.mp (Finset.mem_filter.mp he2).1).1)
              have hU_pos : (0 : ℤ) < (U : ℤ) := by exact_mod_cast (show 0 < U by omega)
              have h3U : ((3 * U : ℕ) : ℤ) = 3 * (U : ℤ) := by push_cast; rfl
              rcases le_max_iff.mp hsep with h1 | h2
              · have := a i1; have := b i1; simp only [ctr₂, ↓reduceIte, Pi.sub_apply, h3U] at *
                have : (7 : ℤ) ≤ p.1 - s.1 ∨ p.1 - s.1 ≤ -7 := by omega
                rcases this with h | h <;> nlinarith
              · have := a i2; have := b i2; simp only [ctr₂, hi12.symm, ↓reduceIte, Pi.sub_apply, h3U] at *
                have : (7 : ℤ) ≤ p.2 - s.2 ∨ p.2 - s.2 ≤ -7 := by omega
                rcases this with h | h <;> nlinarith
            have hres : resRegionCfg (hbox3_in_slab s hs_sq) ω₁ = resRegionCfg (hbox3_in_slab s hs_sq) ω₂ :=
              funext fun e => heq ⟨e.1, (by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbox3_in_slab s hs_sq h1, h2⟩, hbox3_in_slab s hs_sq hd'⟩)⟩ (hdisj e.1 e.2)
            constructor <;> rintro ⟨hs', w, hw, hnb⟩ <;> refine ⟨hs', w, hw, fun ⟨h1, h2⟩ => hnb ⟨?_, ?_⟩⟩
            · have hs2 := (hseed_res (hbox3_in_slab s hs_sq) w
                ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hU_mR_sub s hs_sq w hw)) ω₂).mpr h1
              rw [← hres] at hs2
              exact (hseed_res (hbox3_in_slab s hs_sq) w
                ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hU_mR_sub s hs_sq w hw)) ω₁).mp hs2
            · have ha2 := (harm_res (hbox3_in_slab s hs_sq) w
                ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hU_mR_sub s hs_sq w hw)) ω₂).mpr h2
              rw [← hres] at ha2
              exact (harm_res (hbox3_in_slab s hs_sq) w
                ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hU_mR_sub s hs_sq w hw)) ω₁).mp ha2
            · have hs1 := (hseed_res (hbox3_in_slab s hs_sq) w
                ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hU_mR_sub s hs_sq w hw)) ω₁).mpr h1
              rw [hres] at hs1
              exact (hseed_res (hbox3_in_slab s hs_sq) w
                ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hU_mR_sub s hs_sq w hw)) ω₂).mp hs1
            · have ha1 := (harm_res (hbox3_in_slab s hs_sq) w
                ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hU_mR_sub s hs_sq w hw)) ω₁).mpr h2
              rw [hres] at ha1
              exact (harm_res (hbox3_in_slab s hs_sq) w
                ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hU_mR_sub s hs_sq w hw)) ω₂).mp ha1
          exact ⟨fun h s hs => (hsame s hs).mp (h s hs), fun h s hs => (hsame s hs).mpr (h s hs)⟩
        have hcond := region_cond_any_le hB3_sub hP0 hP1 hq Ap (hbad_single p hp_sq)
          (fun ω => ∀ s ∈ T', badSq ω s) hB_ext
        have hrew : (regionGraph Λ_S).fkEventProb freePartition P q (fun ω => ∀ s ∈ insert p T', badSq ω s) =
            (regionGraph Λ_S).fkEventProb freePartition P q (fun ω => Ap (resRegionCfg hB3_sub ω) ∧ ∀ s ∈ T', badSq ω s) := by
          unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
          have hiff : (∀ s ∈ insert p T', badSq ω s) ↔ (Ap (resRegionCfg hB3_sub ω) ∧ ∀ s ∈ T', badSq ω s) := by
            constructor
            · intro h; refine ⟨?_, fun s hs => h s (Finset.mem_insert_of_mem hs)⟩
              obtain ⟨_, w, hw, hnb⟩ := h p (Finset.mem_insert_self p T')
              refine ⟨w, hw, fun ⟨h1, h2⟩ => hnb ⟨?_, ?_⟩⟩
              · exact (hseed_res hB3_sub w _ ω).mp h1
              · exact (harm_res hB3_sub w _ ω).mp h2
            · rintro ⟨⟨w, hw, hnb⟩, hT'⟩ s hs
              rcases Finset.mem_insert.mp hs with rfl | hs'
              · refine ⟨hp_sq, w, hw, fun ⟨h1, h2⟩ => hnb ⟨?_, ?_⟩⟩
                · exact (hseed_res hB3_sub w _ ω).mpr h1
                · exact (harm_res hB3_sub w _ ω).mpr h2
              · exact hT' s hs'
          by_cases h : ∀ s ∈ insert p T', badSq ω s
          · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
          · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
        rw [hrew, Finset.card_insert_of_notMem hp, pow_succ']
        exact hcond.trans (mul_le_mul_of_nonneg_left (ih ((Finset.subset_insert _ _).trans hT)) hδ0.le)
    have hmono : (regionGraph Λ_S).fkEventProb freePartition P q (fun ω => ∀ s ∈ S, badSq ω s) ≤
        (regionGraph Λ_S).fkEventProb freePartition P q (fun ω => ∀ s ∈ S', badSq ω s) := by
      unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h : ∀ s ∈ S, badSq ω s
      · rw [ite_eq_left h, ite_eq_left (fun s hs => h s (hS'_sub hs))]
      · rw [ite_eq_right h]; split_ifs
        · exact (regionGraph _).fkProb_nonneg _ hP0.le hP1.le hq0 ω
        · exact le_rfl
    have hpow_le : δ ^ S'.card ≤ δ ^ ((S.card : ℝ) / 169) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ_le1 (by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 169)]
        exact_mod_cast (by nlinarith : S.card ≤ S'.card * 169))
    exact hmono.trans ((hind S' (Finset.Subset.refl S')).trans hpow_le)
  -- Pick closest grid center `v_x ∈ sqGrid J` to `x`.
  let clampJ (z : ℤ) : ℤ := max (-(J : ℤ)) (min (J : ℤ) (z / (U : ℤ)))
  let v_x : ℤ × ℤ := (clampJ (x i1), clampJ (x i2))
  have hJnn : (0 : ℤ) ≤ (J : ℤ) := Int.natCast_nonneg J
  have hvx_mem : v_x ∈ sqGrid J :=
    mem_sqGrid_iff.mpr ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _),
      le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩
  have h0_mem : ((0 : ℤ), (0 : ℤ)) ∈ sqGrid J :=
    mem_sqGrid_iff.mpr ⟨by omega, hJnn, by omega, hJnn⟩
  -- Invoke `GoodSquare.good_square_path_prob_ge_half` + `Grid.fk_good_square_sum_lt_half`!
  have hgood_path := good_square_path_prob_ge_half (μ := (regionGraph Λ_S).fkProb freePartition P q)
    (fun ω => (regionGraph Λ_S).fkProb_nonneg _ hP0.le hP1.le hq0 ω)
    ((regionGraph Λ_S).sum_fkProb_eq_one _ hP0.le hP1.le hq0)
    h0_mem hvx_mem badSq hδ0 (fun K => fk_good_square_sum_lt_half hδ0 hδ_small K)
    (fun S hS => by
      refine le_trans (le_of_eq ?_) (hbad_prod S hS)
      unfold fkEventProb; exact Finset.sum_congr rfl fun ω _ => by by_cases h : ∀ s ∈ S, badSq ω s <;> simp [h])
  -- Define increasing event `E_conn`: some site in `B_m` is connected to some site in `ctr₂ v_x + B_m`.
  let E_conn (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ_S}) : Prop :=
    ∃ (a : Site d) (ha : a ∈ Box d m) (b : Site d) (hb : b ∈ translateRegion (ctr₂ v_x) (Box d m)),
      (regionGraph Λ_S).connRel freePartition ω
        ⟨a, Box_subset_Slab (by omega) (by omega) ha⟩
        ⟨b, hbox3_in_slab v_x hvx_mem (translateBox_sub_translateBox (fun _ => by simp; omega) hb)⟩
  have hE_conn_ge : (1 / 4 : ℝ) ≤ (regionGraph Λ_S).fkEventProb freePartition P q E_conn := by
    have hbad_pt : ∀ s ∈ sqGrid J,
        (regionGraph Λ_S).fkEventProb freePartition P q (fun ω => badSq ω s) ≤ δ ^ ((1 : ℝ) / 169) := fun s hs => by
      have h := hbad_prod {s} (Finset.singleton_subset_iff.mpr hs)
      simpa only [Finset.mem_singleton, forall_eq, Finset.card_singleton, Nat.cast_one] using h
    have hbad0 := hbad_pt ((0 : ℤ), (0 : ℤ)) h0_mem
    have hbadv := hbad_pt v_x hvx_mem
    have hδ_lt : δ ^ ((1 : ℝ) / 169) ≤ 1 / 8 := by linarith [hδ_small, Real.rpow_nonneg hδ0.le ((1 : ℝ) / 169)]
    have hsub_good : (regionGraph Λ_S).fkEventProb freePartition P q
          (fun ω => nnConnIn ((sqGrid J).filter fun p => ¬ badSq ω p) ((0 : ℤ), (0 : ℤ)) v_x) -
        (regionGraph Λ_S).fkEventProb freePartition P q (fun ω => badSq ω ((0 : ℤ), (0 : ℤ))) -
        (regionGraph Λ_S).fkEventProb freePartition P q (fun ω => badSq ω v_x) ≤
        (regionGraph Λ_S).fkEventProb freePartition P q E_conn := by
      have hle_sum : (regionGraph Λ_S).fkEventProb freePartition P q
            (fun ω => nnConnIn ((sqGrid J).filter fun p => ¬ badSq ω p) ((0 : ℤ), (0 : ℤ)) v_x) ≤
          (regionGraph Λ_S).fkEventProb freePartition P q E_conn +
          (regionGraph Λ_S).fkEventProb freePartition P q (fun ω => badSq ω ((0 : ℤ), (0 : ℤ))) +
          (regionGraph Λ_S).fkEventProb freePartition P q (fun ω => badSq ω v_x) := by
        unfold fkEventProb; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ω _ => ?_
        have hnn := (regionGraph Λ_S).fkProb_nonneg freePartition hP0.le hP1.le hq0 ω
        by_cases hp : nnConnIn ((sqGrid J).filter fun p => ¬ badSq ω p) ((0 : ℤ), (0 : ℤ)) v_x
        · by_cases h0 : badSq ω ((0 : ℤ), (0 : ℤ))
          · rw [ite_eq_left hp, ite_eq_left h0]; split_ifs <;> linarith
          · by_cases hv : badSq ω v_x
            · rw [ite_eq_left hp, ite_eq_right h0, ite_eq_left hv]; split_ifs <;> linarith
            · have hc : E_conn ω := by
                let goodW (w : Site d) : Prop :=
                  ∃ hw : translateRegion w (Box d (m + R)) ⊆ Λ_S,
                    seedEventAt m κ θ w ((translateBox_sub_translateBox (fun _ => by simp)).trans hw) ω ∧
                    armCapEventAt m R θ w hw ω
                have hseg_conn : ∀ (wp : Site d) (hpw : goodW wp) (wq : Site d) (hqw : goodW wq),
                      (∃ j : Fin d, (∀ i, i ≠ j → wp i = wq i) ∧ (wq j - wp j).natAbs ≤ 1) →
                      (regionGraph Λ_S).connRel freePartition ω
                        ⟨hpw.2.1.choose.1, ((translateBox_sub_translateBox (fun _ => by simp)).trans hpw.1) hpw.2.1.choose.2⟩
                        ⟨hqw.2.1.choose.1, ((translateBox_sub_translateBox (fun _ => by simp)).trans hqw.1) hqw.2.1.choose.2⟩ := by
                  intro wp hpw wq hqw hstep
                  have htb0 : isTestBall m (0 : Site d) (m / 10) := by
                    refine ⟨by have := Nat.div_add_mod m 10; have := Nat.mod_lt m (by norm_num : 0 < 10); linarith [show (m : ℝ) ≤ 20 * ((m / 10 : ℕ) : ℝ) by exact_mod_cast (by omega : m ≤ 20 * (m / 10))],
                      by linarith [show 10 * ((m / 10 : ℕ) : ℝ) ≤ (m : ℝ) by exact_mod_cast (by have := Nat.div_mul_le_self m 10; omega : 10 * (m / 10) ≤ m)],
                      fun z hz => Box_subset_Box_lat (Nat.div_le_div_right (by omega : m ≤ 9 * m)) (by rw [mem_translateRegion_iff] at hz; simpa using hz)⟩
                  have htb_step : isTestBall m (wp - wq) (m / 10) := by
                    obtain ⟨j, hsame, hdist⟩ := hstep
                    refine ⟨htb0.1, htb0.2.1, fun z hz => by
                      rw [mem_translateRegion_iff, mem_Box_iff] at hz; rw [mem_Box_iff]; intro i
                      have hi := hz i; simp only [Pi.sub_apply] at hi
                      have hm10 : m / 10 + 1 ≤ 9 * m / 10 := by omega
                      by_cases hij : i = j
                      · subst hij; constructor <;> omega
                      · have := hsame i hij; constructor <;> omega⟩
                  obtain ⟨w_mid, _, hwu, hwv, hcrp, hcrq⟩ :=
                    overlapping_seed_root_connect hd_pos hR_m hκ_lo hθ hpw.1 hqw.1
                      (c := wp) (by simpa using htb0) htb_step ω
                      hpw.2.1.choose hpw.2.1.choose_spec
                      hqw.2.1.choose hqw.2.1.choose_spec hpw.2.2
                  exact Relation.EqvGen.trans _ _ _
                    (connRel_resRegion_mono ((translateBox_sub_translateBox (fun _ => by simp)).trans hpw.1) ω hcrp)
                    (Relation.EqvGen.symm _ _ (connRel_resRegion_mono ((translateBox_sub_translateBox (fun _ => by simp)).trans hqw.1) ω hcrq))
                have hgw : ∀ s ∈ sqGrid J, ¬ badSq ω s → ∀ w ∈ translateRegion (ctr₂ s) (Box d U), goodW w := by
                  intro s hs hns w hw
                  have hsub := (hU_mR_sub s hs w hw).trans (hbox3_in_slab s hs)
                  have hgood : seedEventAt m κ θ w ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans hsub) ω ∧
                      armCapEventAt m R θ w ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans hsub) ω := by
                    by_contra hno; exact hns ⟨hs, w, hw, hno⟩
                  exact ⟨(translateBox_sub_translateBox (fun _ => by simp; omega)).trans hsub, hgood.1, hgood.2⟩
                have hstep_sq : ∀ (p q : ℤ × ℤ) (hp_s : p ∈ sqGrid J) (hq_s : q ∈ sqGrid J)
                    (hnp : ¬ badSq ω p) (hnq : ¬ badSq ω q), nnAdj p q →
                    let hp0 := hgw p hp_s hnp (ctr₂ p) (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d U))
                    let hq0 := hgw q hq_s hnq (ctr₂ q) (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d U))
                    (regionGraph Λ_S).connRel freePartition ω
                      ⟨hp0.2.1.choose.1, ((translateBox_sub_translateBox (fun _ => by simp)).trans hp0.1) hp0.2.1.choose.2⟩
                      ⟨hq0.2.1.choose.1, ((translateBox_sub_translateBox (fun _ => by simp)).trans hq0.1) hq0.2.1.choose.2⟩ := by
                  intro p q hp_s hq_s hnp hnq hadj
                  have hadj' : ((q.1 - p.1).natAbs = 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ (q.2 - p.2).natAbs = 1) := by
                    unfold nnAdj at hadj; omega
                  let hp0 := hgw p hp_s hnp (ctr₂ p) (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d U))
                  let hq0 := hgw q hq_s hnq (ctr₂ q) (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d U))
                  have hwalk_U : ∀ (k : ℕ), k ≤ U →
                      ∃ (wk : Site d) (hwk : goodW wk),
                        (∀ j : Fin d, j ≠ i1 → j ≠ i2 → wk j = 0) ∧
                        (wk i1 = (U : ℤ) * p.1 + (k : ℤ) * (q.1 - p.1)) ∧
                        (wk i2 = (U : ℤ) * p.2 + (k : ℤ) * (q.2 - p.2)) ∧
                        (regionGraph Λ_S).connRel freePartition ω
                          ⟨hp0.2.1.choose.1, ((translateBox_sub_translateBox (fun _ => by simp)).trans hp0.1) hp0.2.1.choose.2⟩
                          ⟨hwk.2.1.choose.1, ((translateBox_sub_translateBox (fun _ => by simp)).trans hwk.1) hwk.2.1.choose.2⟩ := by
                    intro k hk; induction k with
                    | zero =>
                      refine ⟨ctr₂ p, hp0, fun j h1 h2 => by simp [ctr₂, h1, h2], by simp [ctr₂], by simp [ctr₂, hi12.symm], Relation.EqvGen.refl _⟩
                    | succ k ih =>
                      obtain ⟨wk, hwk, h0k, h1k, h2k, hcrk⟩ := ih (Nat.le_of_succ_le hk)
                      let wk1 : Site d := fun j =>
                        if j = i1 then (U : ℤ) * p.1 + ((k + 1 : ℕ) : ℤ) * (q.1 - p.1)
                        else if j = i2 then (U : ℤ) * p.2 + ((k + 1 : ℕ) : ℤ) * (q.2 - p.2) else 0
                      have hwk1_in : wk1 ∈ translateRegion (ctr₂ p) (Box d U) := mem_translateRegion_iff.mpr (mem_Box_iff.mpr fun j => by
                        dsimp only [wk1, ctr₂, Pi.sub_apply]
                        by_cases h1 : j = i1
                        · subst h1; simp only [↓reduceIte]; rcases hadj' with ⟨h, _⟩ | ⟨h, _⟩
                          · have hsign : q.1 - p.1 = 1 ∨ q.1 - p.1 = -1 := by omega
                            rcases hsign with hs | hs <;> (rw [hs]; constructor <;> omega)
                          · rw [h]; simp
                        · by_cases h2 : j = i2
                          · subst h2; simp only [h1, ↓reduceIte]; rcases hadj' with ⟨_, h'⟩ | ⟨_, h'⟩
                            · rw [h']; simp
                            · have hsign : q.2 - p.2 = 1 ∨ q.2 - p.2 = -1 := by omega
                              rcases hsign with hs | hs <;> (rw [hs]; constructor <;> omega)
                          · simp [h1, h2])
                      have hgw1 := hgw p hp_s hnp wk1 hwk1_in
                      have hst1 : ∃ j : Fin d, (∀ i, i ≠ j → wk i = wk1 i) ∧ (wk1 j - wk j).natAbs ≤ 1 := by
                        rcases hadj' with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
                        · refine ⟨i1, fun i hi => ?_, by rw [h1k]; dsimp only [wk1]; simp only [↓reduceIte]; push_cast; rw [show (U : ℤ) * p.1 + ((k : ℤ) + 1) * (q.1 - p.1) - ((U : ℤ) * p.1 + (k : ℤ) * (q.1 - p.1)) = q.1 - p.1 by ring]; exact ha1.le⟩
                          by_cases h2 : i = i2
                          · subst h2; rw [h2k]; dsimp only [wk1]; simp only [hi12.symm, ↓reduceIte, ha2]; ring
                          · rw [h0k i hi h2]; dsimp only [wk1]; simp [hi, h2]
                        · refine ⟨i2, fun i hi => ?_, by rw [h2k]; dsimp only [wk1]; simp only [hi12.symm, ↓reduceIte]; push_cast; rw [show (U : ℤ) * p.2 + ((k : ℤ) + 1) * (q.2 - p.2) - ((U : ℤ) * p.2 + (k : ℤ) * (q.2 - p.2)) = q.2 - p.2 by ring]; exact ha2.le⟩
                          by_cases h1 : i = i1
                          · subst h1; rw [h1k]; dsimp only [wk1]; simp only [↓reduceIte, ha1]; ring
                          · rw [h0k i h1 hi]; dsimp only [wk1]; simp [h1, hi]
                      exact ⟨wk1, hgw1, fun j h1 h2 => by simp [wk1, h1, h2], by simp [wk1], by simp [wk1, hi12.symm],
                        Relation.EqvGen.trans _ _ _ hcrk (hseg_conn wk hwk wk1 hgw1 hst1)⟩
                  obtain ⟨wU, hwU, h0U, h1U, h2U, hcrU⟩ := hwalk_U U le_rfl
                  have hwU_eq : wU = ctr₂ q := by
                    funext j; by_cases h1 : j = i1
                    · subst h1; rw [h1U]; simp [ctr₂]; ring
                    · by_cases h2 : j = i2
                      · subst h2; rw [h2U]; simp [ctr₂, hi12.symm]; ring
                      · rw [h0U j h1 h2]; simp [ctr₂, h1, h2]
                  exact Relation.EqvGen.trans _ _ _ hcrU
                    (hseg_conn wU hwU (ctr₂ q) hq0 ⟨i1, fun i _ => congrFun hwU_eq i, by rw [congrFun hwU_eq i1]; simp⟩)
                have hchain : ∀ p q,
                    Relation.EqvGen (fun a b => a ∈ (sqGrid J).filter (fun s => ¬ badSq ω s) ∧
                      b ∈ (sqGrid J).filter (fun s => ¬ badSq ω s) ∧ nnAdj a b) p q →
                    ∀ (wp_s : p ∈ sqGrid J) (hnp : ¬ badSq ω p) (wq_s : q ∈ sqGrid J) (hnq : ¬ badSq ω q),
                      let hp0 := hgw p wp_s hnp (ctr₂ p) (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d U))
                      let hq0 := hgw q wq_s hnq (ctr₂ q) (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d U))
                      (regionGraph Λ_S).connRel freePartition ω
                        ⟨hp0.2.1.choose.1, ((translateBox_sub_translateBox (fun _ => by simp)).trans hp0.1) hp0.2.1.choose.2⟩
                        ⟨hq0.2.1.choose.1, ((translateBox_sub_translateBox (fun _ => by simp)).trans hq0.1) hq0.2.1.choose.2⟩ := by
                  intro p q hr; induction hr with
                  | rel a b hab => intro ha hna hb hnb; exact hstep_sq a b ha hb hna hnb hab.2.2
                  | refl _ => intro _ _ _ _; exact Relation.EqvGen.refl _
                  | symm _ _ _ ih => intro ha hna hb hnb; exact Relation.EqvGen.symm _ _ (ih hb hnb ha hna)
                  | trans a b c hab _ ih1 ih2 =>
                    intro ha hna hc hnc
                    have hmem_of : ∀ x y, Relation.EqvGen (fun u v => u ∈ (sqGrid J).filter (fun s => ¬ badSq ω s) ∧
                        v ∈ (sqGrid J).filter (fun s => ¬ badSq ω s) ∧ nnAdj u v) x y →
                        x ≠ y → x ∈ (sqGrid J).filter (fun s => ¬ badSq ω s) ∧ y ∈ (sqGrid J).filter (fun s => ¬ badSq ω s) := by
                      intro x y h hne; induction h with
                      | rel _ _ h' => exact ⟨h'.1, h'.2.1⟩
                      | refl _ => exact (hne rfl).elim
                      | symm _ _ _ ih => exact (ih (fun e => hne e.symm)).symm
                      | trans u v w h1 h2 ihu ihv =>
                        by_cases h1e : u = v
                        · subst h1e; exact ihv hne
                        · by_cases h2e : v = w
                          · subst h2e; exact ihu hne
                          · exact ⟨(ihu h1e).1, (ihv h2e).2⟩
                    by_cases hab_e : a = b
                    · subst hab_e; exact ih2 ha hna hc hnc
                    · have hb_f := (hmem_of a b hab hab_e).2
                      exact Relation.EqvGen.trans _ _ _ (ih1 ha hna (Finset.mem_filter.mp hb_f).1 (Finset.mem_filter.mp hb_f).2)
                        (ih2 (Finset.mem_filter.mp hb_f).1 (Finset.mem_filter.mp hb_f).2 hc hnc)
                have hctr0 : ctr₂ ((0 : ℤ), (0 : ℤ)) = 0 := by funext j; simp [ctr₂]
                have hcr := hchain _ _ hp h0_mem h0 hvx_mem hv
                let hp0 := hgw ((0 : ℤ), (0 : ℤ)) h0_mem h0 (ctr₂ ((0 : ℤ), (0 : ℤ)))
                  (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d U))
                let hv0 := hgw v_x hvx_mem hv (ctr₂ v_x)
                  (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d U))
                have ha0 : hp0.2.1.choose.1 ∈ Box d m := by
                  have h' := mem_translateRegion_iff.mp hp0.2.1.choose.2
                  simpa [hctr0] using h'
                exact ⟨hp0.2.1.choose.1, ha0, hv0.2.1.choose.1, hv0.2.1.choose.2, hcr⟩
              rw [ite_eq_left hp, ite_eq_left hc]; split_ifs <;> linarith
        · rw [ite_eq_right hp]; split_ifs <;> linarith
      linarith
    have hgood_path' : (1 / 2 : ℝ) ≤ (regionGraph Λ_S).fkEventProb freePartition P q
        (fun ω => nnConnIn ((sqGrid J).filter fun p => ¬ badSq ω p) ((0 : ℤ), (0 : ℤ)) v_x) := by
      refine hgood_path.trans (le_of_eq ?_)
      unfold fkEventProb; exact Finset.sum_congr rfl fun ω _ => by
        by_cases h : nnConnIn ((sqGrid J).filter fun p => ¬ badSq ω p) ((0 : ℤ), (0 : ℤ)) v_x
        · rw [ite_eq_left (by convert h), ite_eq_left (by convert h)]
        · rw [ite_eq_right (by intro h'; exact h (by convert h')), ite_eq_right (by intro h'; exact h (by convert h'))]
    linarith [hgood_path', hbad0, hbadv, hδ_lt, hsub_good]
  -- Open `F_0` (edges of `B_m`), `F_vx` (edges of `ctr₂ v_x + B_m`), and `F_x` (path `ctr₂ v_x → x`), apply FKG!
  have hbox_edges : ∀ (c : Site d) (hc : translateRegion c (Box d m) ⊆ Λ_S)
      (hc0 : c ∈ translateRegion c (Box d m)),
      ∃ Fc : Finset {e : LatticeEdge d // e ∈ inducedEdges Λ_S},
        Fc.card ≤ d * (2 * m + 1) ^ d ∧
        ∀ ω, (∀ e ∈ Fc, ω e = true) → ∀ a (ha : a ∈ translateRegion c (Box d m)),
          (regionGraph Λ_S).connRel freePartition ω ⟨c, hc hc0⟩ ⟨a, hc ha⟩ := by
    intro c hc hc0
    let allB := (inducedEdges (translateRegion c (Box d m))).attach.image fun e =>
      (⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc h1, h2⟩, hc hd'⟩⟩ : {e : LatticeEdge d // e ∈ inducedEdges Λ_S})
    refine ⟨allB, (Finset.card_image_le.trans Finset.card_attach.le).trans (by
      have := card_inducedEdges_Box_le d m
      have hcard_eq : (inducedEdges (translateRegion c (Box d m))).card = (inducedEdges (Box d m)).card := by
        refine Finset.card_bij (fun e _ => (e.1 - c, e.2)) ?_ ?_ ?_
        · intro e he; rcases Finset.mem_filter.mp he with ⟨hp', hd'⟩
          have h1 := mem_translateRegion_iff.mp (Finset.mem_product.mp hp').1
          have h2 := mem_translateRegion_iff.mp hd'
          have hst : stepPos (e.1 - c) e.2 = stepPos e.1 e.2 - c := by
            funext j; dsimp only [stepPos, Pi.sub_apply]; by_cases hj : j = e.2 <;> simp [hj]; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩, hst ▸ h2⟩
        · intro a _ b _ h; exact Prod.ext (sub_left_inj.mp (Prod.mk.inj h).1) (Prod.mk.inj h).2
        · intro e he; rcases Finset.mem_filter.mp he with ⟨hp', hd'⟩
          have h1 : c + e.1 ∈ translateRegion c (Box d m) := mem_translateRegion_iff.mpr (by simpa using (Finset.mem_product.mp hp').1)
          have h2 : stepPos (c + e.1) e.2 ∈ translateRegion c (Box d m) := by
            refine mem_translateRegion_iff.mpr ?_
            have hst : stepPos (c + e.1) e.2 - c = stepPos e.1 e.2 := by
              funext j; dsimp only [stepPos, Pi.sub_apply, Pi.add_apply]; by_cases hj : j = e.2 <;> simp [hj]; omega
            rw [hst]; exact hd'
          exact ⟨(c + e.1, e.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩, h2⟩,
            Prod.ext (by simp) rfl⟩
      omega), fun ω hopen a ha => ?_⟩
    obtain ⟨Fp, _, hcr⟩ := exists_slab_path_edges (zero_mem_Slab d m m) (Box_subset_Slab le_rfl le_rfl (mem_translateRegion_iff.mp ha))
    let lift (y : {w : Site d // w ∈ Slab d m m}) : {w : Site d // w ∈ Λ_S} :=
      ⟨c + y.1, hc (mem_translateRegion_iff.mpr (by
        have hy := mem_Slab_iff.mp y.2; rw [mem_Box_iff]; intro j; simp only [Pi.add_apply, Pi.sub_apply, add_sub_cancel_left]
        by_cases hj : j.val < d - 2; exact hy.1 j hj; exact hy.2 j (not_lt.mp hj)))⟩
    have hmap : ∀ u v, (regionGraph (Slab d m m)).connRel freePartition
        (fun e => ω ⟨(c + e.1.1, e.1.2), by
          rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
          have h1 : c + e.1.1 ∈ translateRegion c (Box d m) := mem_translateRegion_iff.mpr (by
            have hy := mem_Slab_iff.mp (Finset.mem_product.mp hp').1; rw [mem_Box_iff]; intro j; simp only [Pi.add_apply, Pi.sub_apply, add_sub_cancel_left]
            by_cases hj : j.val < d - 2; exact hy.1 j hj; exact hy.2 j (not_lt.mp hj))
          have h2 : stepPos (c + e.1.1) e.1.2 ∈ translateRegion c (Box d m) := mem_translateRegion_iff.mpr (by
            have hy := mem_Slab_iff.mp hd'; rw [mem_Box_iff]; intro j
            dsimp only [stepPos, Pi.sub_apply, Pi.add_apply]; by_cases hjj : j = e.1.2
            · subst hjj; simp only [Function.update_self, Pi.add_apply]
              by_cases hj : e.1.2.val < d - 2
              · have := hy.1 e.1.2 hj; dsimp only [stepPos] at this; simp only [Function.update_self] at this; constructor <;> omega
              · have := hy.2 e.1.2 (not_lt.mp hj); dsimp only [stepPos] at this; simp only [Function.update_self] at this; constructor <;> omega
            · simp only [Function.update_of_ne hjj, Pi.add_apply, add_sub_cancel_left]
              by_cases hj : j.val < d - 2
              · have := hy.1 j hj; dsimp only [stepPos] at this; simpa [Function.update_of_ne hjj] using this
              · have := hy.2 j (not_lt.mp hj); dsimp only [stepPos] at this; simpa [Function.update_of_ne hjj] using this)
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc h1, Finset.mem_univ _⟩, hc h2⟩⟩) u v →
        (regionGraph Λ_S).connRel freePartition ω (lift u) (lift v) := by
      intro u v h; induction h with
      | rel p q hpq =>
        rcases hpq with rfl | ⟨e, he, hend⟩
        · exact Relation.EqvGen.refl _
        · refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(c + e.1.1, e.1.2), _⟩, he, ?_⟩)
          rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; refine ⟨Subtype.ext (by change c + e.1.1 = c + p.1; exact congrArg (c + ·) (congrArg Subtype.val h1)),
              Subtype.ext (by
                change stepPos (c + e.1.1) e.1.2 = c + q.1
                have hq := congrArg Subtype.val h2; change stepPos e.1.1 e.1.2 = q.1 at hq
                funext j; have hjq := congrFun hq j; dsimp only [stepPos, Pi.add_apply] at hjq ⊢
                by_cases hj : j = e.1.2
                · subst hj; simp only [Function.update_self, Pi.add_apply] at hjq ⊢; omega
                · simp only [Function.update_of_ne hj, Pi.add_apply] at hjq ⊢; omega)⟩
          · right; refine ⟨Subtype.ext (by change c + e.1.1 = c + q.1; exact congrArg (c + ·) (congrArg Subtype.val h1)),
              Subtype.ext (by
                change stepPos (c + e.1.1) e.1.2 = c + p.1
                have hp := congrArg Subtype.val h2; change stepPos e.1.1 e.1.2 = p.1 at hp
                funext j; have hjp := congrFun hp j; dsimp only [stepPos, Pi.add_apply] at hjp ⊢
                by_cases hj : j = e.1.2
                · subst hj; simp only [Function.update_self, Pi.add_apply] at hjp ⊢; omega
                · simp only [Function.update_of_ne hj, Pi.add_apply] at hjp ⊢; omega)⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    have hcr' := hmap _ _ (hcr _ fun e _ => hopen _ (Finset.mem_image.mpr ⟨⟨(c + e.1.1, e.1.2), by
      rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
      have h1 : c + e.1.1 ∈ translateRegion c (Box d m) := mem_translateRegion_iff.mpr (by
        have hy := mem_Slab_iff.mp (Finset.mem_product.mp hp').1; rw [mem_Box_iff]; intro j; simp only [Pi.add_apply, Pi.sub_apply, add_sub_cancel_left]
        by_cases hj : j.val < d - 2; exact hy.1 j hj; exact hy.2 j (not_lt.mp hj))
      have h2 : stepPos (c + e.1.1) e.1.2 ∈ translateRegion c (Box d m) := mem_translateRegion_iff.mpr (by
        have hy := mem_Slab_iff.mp hd'; rw [mem_Box_iff]; intro j
        dsimp only [stepPos, Pi.sub_apply, Pi.add_apply]; by_cases hjj : j = e.1.2
        · subst hjj; simp only [Function.update_self, Pi.add_apply]
          by_cases hj : e.1.2.val < d - 2
          · have := hy.1 e.1.2 hj; dsimp only [stepPos] at this; simp only [Function.update_self] at this; constructor <;> omega
          · have := hy.2 e.1.2 (not_lt.mp hj); dsimp only [stepPos] at this; simp only [Function.update_self] at this; constructor <;> omega
        · simp only [Function.update_of_ne hjj, Pi.add_apply, add_sub_cancel_left]
          by_cases hj : j.val < d - 2
          · have := hy.1 j hj; dsimp only [stepPos] at this; simpa [Function.update_of_ne hjj] using this
          · have := hy.2 j (not_lt.mp hj); dsimp only [stepPos] at this; simpa [Function.update_of_ne hjj] using this)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩, h2⟩⟩, Finset.mem_attach _ _, rfl⟩))
    have hsrc : lift ⟨0, zero_mem_Slab d m m⟩ = ⟨c, hc hc0⟩ := Subtype.ext (by change c + 0 = c; simp)
    have hdst : lift ⟨a - c, Box_subset_Slab le_rfl le_rfl (mem_translateRegion_iff.mp ha)⟩ = ⟨a, hc ha⟩ :=
      Subtype.ext (by change c + (a - c) = a; abel)
    rwa [hsrc, hdst] at hcr'
  have hF_tot : ∃ F_all : Finset {e : LatticeEdge d // e ∈ inducedEdges Λ_S},
      F_all.card ≤ K_path ∧
      ∀ ω, (∀ e ∈ F_all, ω e = true) → E_conn ω →
        (regionGraph Λ_S).connRel freePartition ω ⟨0, zero_mem_Slab d (4 * U) N'⟩ ⟨x, hx⟩ := by
    have h0_sub : translateRegion (0 : Site d) (Box d m) ⊆ Λ_S := fun w hw =>
      Box_subset_Slab (m := m) (by omega) (by omega) (by rw [mem_translateRegion_iff] at hw; simpa using hw)
    have hvx_sub : translateRegion (ctr₂ v_x) (Box d m) ⊆ Λ_S :=
      (translateBox_sub_translateBox (fun _ => by simp; omega)).trans (hbox3_in_slab v_x hvx_mem)
    obtain ⟨F0, hF0_card, hF0_conn⟩ := hbox_edges 0 h0_sub (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d m))
    obtain ⟨Fv, hFv_card, hFv_conn⟩ := hbox_edges (ctr₂ v_x) hvx_sub (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d m))
    have hvx_m : ctr₂ v_x ∈ Λ_S := hvx_sub (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d m))
    obtain ⟨Fx, hFx_card, hFx_conn⟩ := exists_slab_path_edges hvx_m hx
    have hFx_le : Fx.card ≤ 4 * d * U := by
      refine hFx_card.trans ?_
      have hx_m := mem_Slab_iff.mp hx
      have hJU_ub : (N' : ℤ) < (U : ℤ) * (J : ℤ) + 4 * (U : ℤ) := by
        have hU0 : 0 < U := by omega
        have hdiv_n := Nat.div_add_mod (N' - 3 * U) U
        have hmod_n := Nat.mod_lt (N' - 3 * U) hU0
        have h1 : N' - 3 * U < U * J + U := by dsimp only [J]; omega
        have h2 : N' < U * J + 4 * U := by omega
        exact_mod_cast h2
      have hclamp_bd : ∀ z : ℤ, -(N' : ℤ) ≤ z → z ≤ (N' : ℤ) → (z - (U : ℤ) * clampJ z).natAbs ≤ 4 * U := fun z hzlo hzhi => by
        dsimp only [clampJ]
        have hU0 : (0 : ℤ) < (U : ℤ) := by omega
        have hdiv := Int.emod_add_mul_ediv z (U : ℤ)
        have hnn := Int.emod_nonneg z hU0.ne'
        have hlt := Int.emod_lt_of_pos z hU0
        by_cases hhi : (J : ℤ) ≤ z / (U : ℤ)
        · rw [min_eq_left hhi, max_eq_right (by omega : -(J : ℤ) ≤ (J : ℤ))]
          have : (U : ℤ) * (J : ℤ) ≤ z := by nlinarith
          omega
        · rw [min_eq_right (le_of_not_ge hhi)]
          by_cases hlo : z / (U : ℤ) ≤ -(J : ℤ)
          · rw [max_eq_left hlo]
            have : z < (U : ℤ) * (-(J : ℤ) + 1) := by nlinarith
            have : z - (U : ℤ) * -(J : ℤ) = z + (U : ℤ) * (J : ℤ) := by ring
            have : z + (U : ℤ) * (J : ℤ) < (U : ℤ) := by nlinarith
            omega
          · rw [max_eq_right (le_of_not_ge hlo)]
            omega
      calc ∑ j : Fin d, (x j - ctr₂ v_x j).natAbs
          ≤ ∑ _j : Fin d, (4 * U) := Finset.sum_le_sum fun j _ => by
            by_cases h1 : j = i1
            · subst h1; simp only [ctr₂, ↓reduceIte, v_x]
              have := hx_m.2 i1 (by dsimp only [i1]; omega)
              exact hclamp_bd (x i1) this.1 this.2
            · by_cases h2 : j = i2
              · subst h2; simp only [ctr₂, hi12.symm, ↓reduceIte, v_x]
                have := hx_m.2 i2 (by dsimp only [i2]; omega)
                exact hclamp_bd (x i2) this.1 this.2
              · simp only [ctr₂, h1, h2, ↓reduceIte, sub_zero]
                have hlt : j.val < d - 2 := by
                  by_contra hc; have hj := j.isLt
                  have hne1 : j.val ≠ d - 2 := fun e => h1 (Fin.ext e)
                  have hne2 : j.val ≠ d - 1 := fun e => h2 (Fin.ext e)
                  omega
                have := hx_m.1 j hlt; omega
        _ = 4 * d * U := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hcard_tot : (F0 ∪ Fv ∪ Fx).card ≤ K_path := by
      have h1 := Finset.card_union_le (F0 ∪ Fv) Fx
      have h2 := Finset.card_union_le F0 Fv
      dsimp only [K_path]
      linarith [h1, h2, hF0_card, hFv_card, hFx_le]
    exact ⟨F0 ∪ Fv ∪ Fx, hcard_tot, fun ω hopen hE => by
      obtain ⟨a, ha, b, hb, hcr⟩ := hE
      have h0a := hF0_conn ω (fun e he => hopen e (Finset.mem_union_left _ (Finset.mem_union_left _ he))) a
        (mem_translateRegion_iff.mpr (by simpa using ha))
      have hvb := Relation.EqvGen.symm _ _ (hFv_conn ω (fun e he => hopen e (Finset.mem_union_left _ (Finset.mem_union_right _ he))) b hb)
      have hvx := hFx_conn ω (fun e he => hopen e (Finset.mem_union_right _ he))
      exact Relation.EqvGen.trans _ _ _ h0a (Relation.EqvGen.trans _ _ _ hcr (Relation.EqvGen.trans _ _ _ hvb hvx))⟩
  obtain ⟨F_all, hFall_card, hFall_imp⟩ := hF_tot
  have hfkg := (regionGraph Λ_S).fk_fkg_events freePartition hP0.le hP1.le hq
    (fun ω₁ ω₂ hle hE => by
      obtain ⟨a, ha, b, hb, hcr⟩ := hE
      exact ⟨a, ha, b, hb, connRel_mono_cfg _ freePartition hle hcr⟩)
    (fun ω₁ ω₂ hle hall e he => hle e (hall e he))
    (A := E_conn) (B := fun ω => ∀ e ∈ F_all, ω e = true)
  have hfe := fkEventProb_open_finset_ge (regionGraph Λ_S) freePartition hP0 hP1 hq F_all
  have hpow := pow_le_pow_of_le_one hpmin_pos.le hpmin_le1 hFall_card
  have hsub : (regionGraph Λ_S).fkEventProb freePartition P q (fun ω => E_conn ω ∧ ∀ e ∈ F_all, ω e = true) ≤
      (regionGraph Λ_S).fkEventProb freePartition P q
        (fun ω => (regionGraph Λ_S).connRel freePartition ω ⟨0, zero_mem_Slab d (4 * U) N'⟩ ⟨x, hx⟩) := by
    unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : E_conn ω ∧ ∀ e ∈ F_all, ω e = true
    · rw [ite_eq_left h, ite_eq_left (hFall_imp ω h.2 h.1)]
    · rw [ite_eq_right h]; split_ifs
      · exact (regionGraph _).fkProb_nonneg _ hP0.le hP1.le hq0 ω
      · exact le_rfl
  exact (mul_le_mul hE_conn_ge (hpow.trans hfe) (by positivity) (by linarith [hE_conn_ge])).trans (hfkg.trans hsub)

end FkSlab
