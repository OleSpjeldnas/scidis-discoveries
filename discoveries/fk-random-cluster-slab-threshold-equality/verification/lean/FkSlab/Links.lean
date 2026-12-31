import FkSlab.Local

/-!
# Domain Comparison, Integrated Derivatives, Deficits, and Amplification (§1, §3)

This module proves (with zero `sorry` and standard axioms only):
1. `compCount_le_of_le` and `compCount_free_le_add_card` (identifying vertices in `S` reduces
   the component count by at most `|S|`).
2. `fkZ_ratio_bounds` and `fk_integrated_edge_discrepancy` (§1):
   `∫ t in a..b, ∑_e (E^{ξ₂}_t[ω_e] - E^{ξ₁}_t[ω_e]) ≤ (1/4) * B * log q`.
3. `fk_russo_integrated`:
   `∫ t in a..b, ∑_e Cov_t(f, ω_e) ≤ (1/4) * (E_b f - E_a f)`.
4. `fk_holley_cond_dec`: conditioning a finite FK measure on any decreasing event `B` of
   positive probability is stochastically dominated by the unconditional measure.
5. `fk_deficit_cs_bound` (§3): Cauchy–Schwarz lower bound on expected sum of squared
   nonboundary component populations in terms of lost boundary arms and expected changed edges.
6. `fk_amplification_step` and `fk_amplification_iter` (§3): iterating
   `z_{j+1} - z_j ≥ ρ * z_j * (1 - z_{j+1})` (`ρ ≥ 4`) triples the probability while `≤ 1/2`
   and divides failure by `3` per step once `≥ 1/2`.
-/

namespace FkSlab.FinGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### Partition function ratio bounds and integrated edge discrepancy (§1) -/

/-- Coarsening the boundary partition (`ξ₁ ≤ ξ₂`) cannot increase the component count. -/
lemma compCount_le_of_le (G : FinGraph V E) {ξ₁ ξ₂ : Setoid V} (hξ : ξ₁ ≤ ξ₂) (ω : Config E) :
    G.compCount ξ₂ ω ≤ G.compCount ξ₁ ω := by
  classical
  unfold compCount
  letI : DecidableRel (G.connSetoid ξ₁ ω).r := Classical.decRel _
  letI : DecidableRel (G.connSetoid ξ₂ ω).r := Classical.decRel _
  let f : Quotient (G.connSetoid ξ₁ ω) → Quotient (G.connSetoid ξ₂ ω) :=
    Quotient.lift (Quotient.mk _) fun a b hab => Quotient.sound (by
      induction hab with
      | rel x y hxy =>
        rcases hxy with hξxy | ⟨e, he, h⟩
        · exact Relation.EqvGen.rel x y (Or.inl (hξ hξxy))
        · exact Relation.EqvGen.rel x y (Or.inr ⟨e, he, h⟩)
      | refl x => exact Relation.EqvGen.refl x
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
  have hsurj : Function.Surjective f := fun q =>
    Quotient.inductionOn q fun v => ⟨Quotient.mk _ v, rfl⟩
  exact Fintype.card_le_of_surjective f hsurj

/-- Identifying vertices only inside a finite set `S` reduces the number of connected components
by at most `S.card`. -/
lemma compCount_free_le_add_card (G : FinGraph V E) {ξ : Setoid V} (S : Finset V)
    (hξ_out : ∀ v w : V, ξ.r v w → v = w ∨ (v ∈ S ∧ w ∈ S)) (ω : Config E) :
    G.compCount freePartition ω ≤ G.compCount ξ ω + S.card := by
  classical
  letI : DecidableRel (G.connSetoid ξ ω).r := Classical.decRel _
  letI : DecidableRel (G.connSetoid freePartition ω).r := Classical.decRel _
  have hreach : ∀ a b : V, G.connRel ξ ω a b →
      G.connRel freePartition ω a b ∨
      ((∃ s ∈ S, G.connRel freePartition ω a s) ∧
       (∃ s ∈ S, G.connRel freePartition ω b s)) := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      rcases hxy with hξxy | ⟨e, he, h⟩
      · rcases hξ_out x y hξxy with rfl | ⟨hx, hy⟩
        · exact Or.inl (Relation.EqvGen.refl x)
        · exact Or.inr ⟨⟨x, hx, Relation.EqvGen.refl x⟩, ⟨y, hy, Relation.EqvGen.refl y⟩⟩
      · exact Or.inl (Relation.EqvGen.rel x y (Or.inr ⟨e, he, h⟩))
    | refl x => exact Or.inl (Relation.EqvGen.refl x)
    | symm x y _ ih =>
      rcases ih with h | ⟨hx, hy⟩
      · exact Or.inl (Relation.EqvGen.symm _ _ h)
      · exact Or.inr ⟨hy, hx⟩
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨hx, hy1⟩ <;> rcases ih2 with h2 | ⟨hy2, hz⟩
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
      · obtain ⟨s, hs, hys⟩ := hy2
        exact Or.inr ⟨⟨s, hs, Relation.EqvGen.trans _ _ _ h1 hys⟩, hz⟩
      · obtain ⟨s, hs, hys⟩ := hy1
        exact Or.inr ⟨hx, ⟨s, hs, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) hys⟩⟩
      · exact Or.inr ⟨hx, hz⟩
  let g : Quotient (G.connSetoid ξ ω) ⊕ {x : V // x ∈ S} → Quotient (G.connSetoid freePartition ω) :=
    Sum.elim (fun q => Quotient.mk _ q.out) (fun s => Quotient.mk _ s.1)
  have hsurj : Function.Surjective g := fun q₀ => by
    refine Quotient.inductionOn q₀ fun v => ?_
    let q := Quotient.mk (G.connSetoid ξ ω) v
    have hqv : G.connRel ξ ω q.out v := Quotient.exact (Quotient.out_eq q)
    rcases hreach q.out v hqv with h | ⟨_, ⟨s, hs, hvs⟩⟩
    · exact ⟨Sum.inl q, Quotient.sound h⟩
    · exact ⟨Sum.inr ⟨s, hs⟩, Quotient.sound (Relation.EqvGen.symm _ _ hvs)⟩
  have hcard := Fintype.card_le_of_surjective g hsurj
  simpa [compCount, Fintype.card_sum, Fintype.card_coe] using hcard

/-- Partition function ratio bounds under boundary coarsening `ξ₁ ≤ ξ₂` with component loss `≤ B`. -/
lemma fkZ_ratio_bounds (G : FinGraph V E) {ξ₁ ξ₂ : Setoid V} {p q : ℝ} {B : ℕ}
    (hξ : ξ₁ ≤ ξ₂) (hB : ∀ ω : Config E, G.compCount ξ₁ ω ≤ G.compCount ξ₂ ω + B)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q) :
    G.fkZ ξ₂ p q ≤ G.fkZ ξ₁ p q ∧ G.fkZ ξ₁ p q ≤ q ^ B * G.fkZ ξ₂ p q := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  unfold fkZ
  constructor
  · refine Finset.sum_le_sum fun ω _ => ?_
    unfold fkWeight
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hq (G.compCount_le_of_le hξ ω))
      (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _))
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    unfold fkWeight
    have hpow : q ^ G.compCount ξ₁ ω ≤ q ^ B * q ^ G.compCount ξ₂ ω := by
      rw [← pow_add]; exact pow_le_pow_right₀ hq (by have := hB ω; omega)
    have hnn : 0 ≤ p ^ openCount ω * (1 - p) ^ closedCount ω :=
      mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)
    calc p ^ openCount ω * (1 - p) ^ closedCount ω * q ^ G.compCount ξ₁ ω
        ≤ p ^ openCount ω * (1 - p) ^ closedCount ω * (q ^ B * q ^ G.compCount ξ₂ ω) :=
          mul_le_mul_of_nonneg_left hpow hnn
      _ = q ^ B * (p ^ openCount ω * (1 - p) ^ closedCount ω * q ^ G.compCount ξ₂ ω) := by ring

/-- Continuity of `t ↦ G.fkZ ξ t q`. -/
lemma continuous_fkZ (G : FinGraph V E) (ξ : Setoid V) (q : ℝ) :
    Continuous (fun t => G.fkZ ξ t q) := by
  unfold fkZ fkWeight
  have hsum : ∀ (s : Finset (Config E)),
      Continuous (fun t : ℝ => ∑ ω ∈ s, t ^ openCount ω * (1 - t) ^ closedCount ω * q ^ G.compCount ξ ω) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((continuous_pow _).mul ((continuous_const.sub continuous_id).pow _)).mul continuous_const).add ih
  exact hsum Finset.univ

/-- Continuity of `t ↦ G.fkExpect ξ t q f` on `(0, 1)`. -/
lemma continuousOn_fkExpect (G : FinGraph V E) (ξ : Setoid V) {q : ℝ} (hq : 0 < q)
    (f : Config E → ℝ) :
    ContinuousOn (fun t => G.fkExpect ξ t q f) (Set.Ioo (0 : ℝ) 1) := by
  unfold fkExpect fkProb
  have hsum : ∀ (s : Finset (Config E)),
      ContinuousOn (fun t : ℝ => ∑ ω ∈ s, G.fkWeight ξ t q ω / G.fkZ ξ t q * f ω) (Set.Ioo (0 : ℝ) 1) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hw : Continuous (fun t => G.fkWeight ξ t q a) := by
        unfold fkWeight
        exact ((continuous_pow _).mul ((continuous_const.sub continuous_id).pow _)).mul continuous_const
      exact ((hw.continuousOn.div (G.continuous_fkZ ξ q).continuousOn
        fun (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) => (G.fkZ_pos ξ ht.1 ht.2 hq).ne').mul continuousOn_const).add ih
  exact hsum Finset.univ

/-- Integrated edge discrepancy bound (§1):
for any finite graph `G` with `ξ₁ ≤ ξ₂` and `compCount ξ₁ ω ≤ compCount ξ₂ ω + B`,
for all `0 < a ≤ b < 1` and `q ≥ 1`,
`∫ t in a..b, ∑_e (E^{ξ₂}_t[ω_e] - E^{ξ₁}_t[ω_e]) ≤ (1/4) * B * log q`. -/
theorem fk_integrated_edge_discrepancy (G : FinGraph V E) {ξ₁ ξ₂ : Setoid V} {q a b : ℝ} {B : ℕ}
    (hξ : ξ₁ ≤ ξ₂) (hB : ∀ ω : Config E, G.compCount ξ₁ ω ≤ G.compCount ξ₂ ω + B)
    (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1) (hq : 1 ≤ q) :
    (∫ t in a..b, ∑ e : E,
      (G.fkExpect ξ₂ t q (fun ω => if ω e = true then 1 else 0) -
       G.fkExpect ξ₁ t q (fun ω => if ω e = true then 1 else 0))) ≤
    (1 / 4 : ℝ) * (B : ℝ) * Real.log q := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let F (t : ℝ) : ℝ := Real.log (G.fkZ ξ₂ t q) - Real.log (G.fkZ ξ₁ t q)
  let d (t : ℝ) : ℝ := ∑ e : E,
    (G.fkExpect ξ₂ t q (fun ω => if ω e = true then 1 else 0) -
     G.fkExpect ξ₁ t q (fun ω => if ω e = true then 1 else 0))
  have hF_deriv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt F (d t / (t * (1 - t))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
    have hd2 := G.hasDerivAt_log_fkZ ξ₂ hq0 ht0 ht1
    have hd1 := G.hasDerivAt_log_fkZ ξ₁ hq0 ht0 ht1
    have hsub := hd2.sub hd1
    convert hsub using 1
    have hopen : ∀ ξ : Setoid V,
        G.fkExpect ξ t q (fun ω => (openCount ω : ℝ)) =
        ∑ e : E, G.fkExpect ξ t q (fun ω => if ω e = true then 1 else 0) := fun ξ => by
      unfold fkExpect
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← Finset.mul_sum]; congr 1
      unfold openCount; simp [Finset.sum_boole]
    dsimp only [d]; rw [Finset.sum_sub_distrib, ← hopen ξ₂, ← hopen ξ₁]; ring
  have hsub_Ioo : Set.uIcc a b ⊆ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hab]
    exact fun t ht => ⟨lt_of_lt_of_le ha0 ht.1, lt_of_le_of_lt ht.2 hb1⟩
  have hd_cont : ContinuousOn d (Set.uIcc a b) := by
    have hsum : ∀ (s : Finset E), ContinuousOn (fun t => ∑ e ∈ s,
        (G.fkExpect ξ₂ t q (fun ω => if ω e = true then 1 else 0) -
         G.fkExpect ξ₁ t q (fun ω => if ω e = true then 1 else 0))) (Set.uIcc a b) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert e s he ih =>
        simp_rw [Finset.sum_insert he]
        exact (((G.continuousOn_fkExpect ξ₂ hq0 _).mono hsub_Ioo).sub
          ((G.continuousOn_fkExpect ξ₁ hq0 _).mono hsub_Ioo)).add ih
    exact hsum Finset.univ
  have hg_cont : ContinuousOn (fun t => d t / (t * (1 - t))) (Set.uIcc a b) :=
    hd_cont.div ((continuous_id.mul (continuous_const.sub continuous_id)).continuousOn)
      fun t ht => (mul_pos (hsub_Ioo ht).1 (sub_pos.mpr (hsub_Ioo ht).2)).ne'
  have hftc : (∫ t in a..b, d t / (t * (1 - t))) = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hg_cont.intervalIntegrable
  have hd_nn : ∀ t ∈ Set.Icc a b, 0 ≤ d t := fun t ht =>
    Finset.sum_nonneg fun e _ => sub_nonneg.mpr <|
      G.fk_mono hξ (lt_of_lt_of_le ha0 ht.1).le le_rfl (lt_of_le_of_lt ht.2 hb1).le hq fun ω₁ ω₂ hle => by
        by_cases h1 : ω₁ e = true
        · rw [if_pos h1, if_pos (hle e h1)]
        · rw [if_neg h1]; split_ifs <;> norm_num
  have hpt_le : ∀ t ∈ Set.Icc a b, d t ≤ (1 / 4 : ℝ) * (d t / (t * (1 - t))) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
    have hprod_pos : 0 < t * (1 - t) := mul_pos ht0 (sub_pos.mpr ht1)
    have hprod_le : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    rw [show (1 / 4 : ℝ) * (d t / (t * (1 - t))) = d t * (1 / 4) / (t * (1 - t)) by ring]
    rw [le_div_iff₀ hprod_pos]
    exact mul_le_mul_of_nonneg_left hprod_le (hd_nn t ht)
  have hint_le : (∫ t in a..b, d t) ≤ (1 / 4 : ℝ) * (∫ t in a..b, d t / (t * (1 - t))) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab hd_cont.intervalIntegrable
      (hg_cont.intervalIntegrable.const_mul (1 / 4)) hpt_le
  have hFb_le : F b ≤ 0 := by
    have hb := (G.fkZ_ratio_bounds hξ hB (lt_of_lt_of_le ha0 hab).le hb1.le hq).1
    have hZ2 : 0 < G.fkZ ξ₂ b q := G.fkZ_pos ξ₂ (lt_of_lt_of_le ha0 hab) hb1 hq0
    dsimp only [F]; linarith [Real.log_le_log hZ2 hb]
  have hFa_ge : -((B : ℝ) * Real.log q) ≤ F a := by
    have ha := (G.fkZ_ratio_bounds hξ hB ha0.le (hab.trans hb1.le) hq).2
    have hZ1 : 0 < G.fkZ ξ₁ a q := G.fkZ_pos ξ₁ ha0 (lt_of_le_of_lt hab hb1) hq0
    have hZ2 : 0 < G.fkZ ξ₂ a q := G.fkZ_pos ξ₂ ha0 (lt_of_le_of_lt hab hb1) hq0
    have hlog := Real.log_le_log hZ1 ha
    rw [Real.log_mul (pow_pos hq0 B).ne' hZ2.ne', Real.log_pow] at hlog
    dsimp only [F]; linarith
  calc (∫ t in a..b, d t)
      ≤ (1 / 4 : ℝ) * (∫ t in a..b, d t / (t * (1 - t))) := hint_le
    _ = (1 / 4 : ℝ) * (F b - F a) := by rw [hftc]
    _ ≤ (1 / 4 : ℝ) * (B : ℝ) * Real.log q := by linarith [hFb_le, hFa_ge]

/-- Integrated Russo derivative bound: for any increasing observable `f : Config E → ℝ`,
`∫ t in a..b, ∑_e Cov_t(f, ω_e) ≤ (1/4) * (E_b f - E_a f)`. -/
theorem fk_russo_integrated (G : FinGraph V E) (ξ : Setoid V) {q a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1) (hq : 1 ≤ q)
    {f : Config E → ℝ} (hf : IsIncreasing f) :
    (∫ t in a..b, ∑ e : E, G.fkCov ξ t q f (fun ω => if ω e = true then 1 else 0)) ≤
    (1 / 4 : ℝ) * (G.fkExpect ξ b q f - G.fkExpect ξ a q f) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let s (t : ℝ) : ℝ := ∑ e : E, G.fkCov ξ t q f (fun ω => if ω e = true then 1 else 0)
  have hsub_Ioo : Set.uIcc a b ⊆ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hab]
    exact fun t ht => ⟨lt_of_lt_of_le ha0 ht.1, lt_of_le_of_lt ht.2 hb1⟩
  have hs_cont : ContinuousOn s (Set.uIcc a b) := by
    have hsum : ∀ (u : Finset E), ContinuousOn (fun t => ∑ e ∈ u,
        G.fkCov ξ t q f (fun ω => if ω e = true then 1 else 0)) (Set.uIcc a b) := by
      intro u; induction u using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert e u he ih =>
        simp_rw [Finset.sum_insert he]
        have hc1 := (G.continuousOn_fkExpect ξ hq0 (fun ω => f ω * if ω e = true then 1 else 0)).mono hsub_Ioo
        have hc2 := (G.continuousOn_fkExpect ξ hq0 f).mono hsub_Ioo
        have hc3 := (G.continuousOn_fkExpect ξ hq0 (fun ω => if ω e = true then 1 else 0)).mono hsub_Ioo
        exact (hc1.sub (hc2.mul hc3)).add ih
    exact hsum Finset.univ
  have hg_cont : ContinuousOn (fun t => s t / (t * (1 - t))) (Set.uIcc a b) :=
    hs_cont.div ((continuous_id.mul (continuous_const.sub continuous_id)).continuousOn)
      fun t ht => (mul_pos (hsub_Ioo ht).1 (sub_pos.mpr (hsub_Ioo ht).2)).ne'
  have hftc : (∫ t in a..b, s t / (t * (1 - t))) =
      G.fkExpect ξ b q f - G.fkExpect ξ a q f :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => G.hasDerivAt_fkExpect ξ hq0 f (hsub_Ioo ht).1 (hsub_Ioo ht).2)
      hg_cont.intervalIntegrable
  have hs_nn : ∀ t ∈ Set.Icc a b, 0 ≤ s t := fun t ht =>
    Finset.sum_nonneg fun e _ => G.fk_fkg ξ (lt_of_lt_of_le ha0 ht.1).le
      (lt_of_le_of_lt ht.2 hb1).le hq hf fun ω₁ ω₂ hle => by
        by_cases h1 : ω₁ e = true
        · rw [if_pos h1, if_pos (hle e h1)]
        · rw [if_neg h1]; split_ifs <;> norm_num
  have hpt_le : ∀ t ∈ Set.Icc a b, s t ≤ (1 / 4 : ℝ) * (s t / (t * (1 - t))) := by
    intro t ht
    have hprod_pos : 0 < t * (1 - t) := mul_pos (lt_of_lt_of_le ha0 ht.1) (sub_pos.mpr (lt_of_le_of_lt ht.2 hb1))
    have hprod_le : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    rw [show (1 / 4 : ℝ) * (s t / (t * (1 - t))) = s t * (1 / 4) / (t * (1 - t)) by ring]
    rw [le_div_iff₀ hprod_pos]
    exact mul_le_mul_of_nonneg_left hprod_le (hs_nn t ht)
  calc (∫ t in a..b, s t)
      ≤ (∫ t in a..b, (1 / 4 : ℝ) * (s t / (t * (1 - t)))) :=
        intervalIntegral.integral_mono_on hab hs_cont.intervalIntegrable
          (hg_cont.intervalIntegrable.const_mul (1 / 4)) hpt_le
    _ = (1 / 4 : ℝ) * (∫ t in a..b, s t / (t * (1 - t))) :=
        intervalIntegral.integral_const_mul _ _
    _ = (1 / 4 : ℝ) * (G.fkExpect ξ b q f - G.fkExpect ξ a q f) := by rw [hftc]

/-! ### Holley conditioning on decreasing events -/

/-- Conditioning a finite FK measure on any decreasing event `B` of positive probability
satisfies the two-function Holley inequality below the unconditional measure:
for any `f, g : Config E → ℝ` with `∀ ω₁ ≤ ω₂, f ω₁ ≤ g ω₂`,
`E[f | B] ≤ E[g]`. -/
theorem fk_holley_cond_dec (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (B : Config E → Prop) [DecidablePred B]
    (hB_dec : ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → B ω₂ → B ω₁)
    (hB_pos : 0 < G.fkEventProb ξ p q B)
    {f g : Config E → ℝ} (hfg : ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → f ω₁ ≤ g ω₂) :
    (∑ ω : Config E, if B ω then G.fkProb ξ p q ω * f ω else 0) / G.fkEventProb ξ p q B ≤
    G.fkExpect ξ p q g := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let μ (ω : Config E) : ℝ := if B ω then G.fkProb ξ p q ω / G.fkEventProb ξ p q B else 0
  let ν (ω : Config E) : ℝ := G.fkProb ξ p q ω
  have hμ_nn : ∀ ω, 0 ≤ μ ω := fun ω => by
    dsimp only [μ]; split_ifs
    · exact div_nonneg (G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω) hB_pos.le
    · exact le_rfl
  have hν_nn : ∀ ω, 0 ≤ ν ω := fun ω => G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω
  have hμ_sum : ∑ ω, μ ω = 1 := by
    dsimp only [μ]
    calc (∑ ω, if B ω then G.fkProb ξ p q ω / G.fkEventProb ξ p q B else 0)
        = (∑ ω, if B ω then G.fkProb ξ p q ω else 0) / G.fkEventProb ξ p q B := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ = G.fkEventProb ξ p q B / G.fkEventProb ξ p q B := by
          congr 1; unfold fkEventProb; exact Finset.sum_congr rfl fun _ _ => by congr 1
      _ = 1 := div_self hB_pos.ne'
  have hν_sum : ∑ ω, ν ω = 1 := G.sum_fkProb_eq_one ξ hp0.le hp1.le hq0
  have hZ : 0 < G.fkZ ξ p q := G.fkZ_pos ξ hp0 hp1 hq0
  have hcond : ∀ ω₁ ω₂, μ ω₁ * ν ω₂ ≤ ν (cfgMax ω₁ ω₂) * μ (cfgMin ω₁ ω₂) := by
    intro ω₁ ω₂; dsimp only [μ, ν]
    by_cases h1 : B ω₁
    · have hmin : B (cfgMin ω₁ ω₂) :=
        hB_dec (cfgMin ω₁ ω₂) ω₁ (fun e he => by simp only [cfgMin, Bool.and_eq_true] at he; exact he.1) h1
      rw [if_pos h1, if_pos hmin]
      unfold fkProb
      have hden_pos : 0 < G.fkZ ξ p q * G.fkZ ξ p q * G.fkEventProb ξ p q B :=
        mul_pos (mul_pos hZ hZ) hB_pos
      have hLHS : G.fkWeight ξ p q ω₁ / G.fkZ ξ p q / G.fkEventProb ξ p q B *
            (G.fkWeight ξ p q ω₂ / G.fkZ ξ p q) =
          G.fkWeight ξ p q ω₁ * G.fkWeight ξ p q ω₂ / (G.fkZ ξ p q * G.fkZ ξ p q * G.fkEventProb ξ p q B) := by
        field_simp
      have hRHS : G.fkWeight ξ p q (cfgMax ω₁ ω₂) / G.fkZ ξ p q *
            (G.fkWeight ξ p q (cfgMin ω₁ ω₂) / G.fkZ ξ p q / G.fkEventProb ξ p q B) =
          G.fkWeight ξ p q (cfgMax ω₁ ω₂) * G.fkWeight ξ p q (cfgMin ω₁ ω₂) /
            (G.fkZ ξ p q * G.fkZ ξ p q * G.fkEventProb ξ p q B) := by
        field_simp
      rw [hLHS, hRHS]
      exact div_le_div_of_nonneg_right (G.fkWeight_holley le_rfl hp0 le_rfl hp1 hq ω₁ ω₂) hden_pos.le
    · rw [if_neg h1, zero_mul]
      exact mul_nonneg (G.fkProb_nonneg ξ hp0.le hp1.le hq0 _) (by
        split_ifs
        · exact div_nonneg (G.fkProb_nonneg ξ hp0.le hp1.le hq0 _) hB_pos.le
        · exact le_rfl)
  have hhol := holley_inequality_two hμ_nn hν_nn hμ_sum hν_sum hcond hfg
  have hLHS : ∑ ω, μ ω * f ω =
      (∑ ω : Config E, if B ω then G.fkProb ξ p q ω * f ω else 0) / G.fkEventProb ξ p q B := by
    dsimp only [μ]; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  rwa [hLHS] at hhol

/-! ### Deficit Cauchy–Schwarz bound (§3) -/

/-- Finite Cauchy–Schwarz inequality used in §3 (*Deficits*):
if nonnegative class sizes `(n_i)_{i ∈ s}` have total mass at least `m` and `s.card ≤ K`,
then `m^2 ≤ K * ∑_{i ∈ s} n_i^2`. -/
lemma deficit_cs_finite {ι : Type*} (s : Finset ι) (n : ι → ℝ) {m K : ℝ}
    (hm0 : 0 ≤ m) (hsum : m ≤ ∑ i ∈ s, n i) (hcard : (s.card : ℝ) ≤ K) :
    m ^ 2 ≤ K * ∑ i ∈ s, n i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) n
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  calc m ^ 2 ≤ (∑ i ∈ s, n i) ^ 2 := pow_le_pow_left₀ hm0 hsum 2
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, n i ^ 2 := hcs
    _ ≤ K * ∑ i ∈ s, n i ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Expected deficit Cauchy–Schwarz bound (§3):
for any probability measure `μ` on a finite type `Ω`, if `M(ω) ≥ 0` is the number of lost sites,
`K(ω) ≥ 0` bounds the number of affected components (with `K(ω) = 0 → M(ω) = 0`),
and `Q(ω) ≥ ∑ n_i(ω)^2` satisfies `M(ω)^2 ≤ K(ω) * Q(ω)`, then
`(E_μ[M])^2 ≤ E_μ[K] * E_μ[Q]`. -/
lemma deficit_cs_expect {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ_nn : ∀ ω, 0 ≤ μ ω)
    (M K Q : Ω → ℝ) (hK_nn : ∀ ω, 0 ≤ K ω) (hQ_nn : ∀ ω, 0 ≤ Q ω)
    (hMKQ : ∀ ω, M ω ^ 2 ≤ K ω * Q ω) :
    (∑ ω, μ ω * M ω) ^ 2 ≤ (∑ ω, μ ω * K ω) * (∑ ω, μ ω * Q ω) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω => Real.sqrt (μ ω * K ω)) (fun ω => Real.sqrt (μ ω * Q ω))
  have habs : |∑ ω, μ ω * M ω| ≤ ∑ ω, Real.sqrt (μ ω * K ω) * Real.sqrt (μ ω * Q ω) := by
    calc |∑ ω, μ ω * M ω| ≤ ∑ ω, |μ ω * M ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω, Real.sqrt (μ ω * K ω) * Real.sqrt (μ ω * Q ω) := Finset.sum_le_sum fun ω _ => by
          have hsq : |μ ω * M ω| ^ 2 ≤ (Real.sqrt (μ ω * K ω) * Real.sqrt (μ ω * Q ω)) ^ 2 := by
            rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (hμ_nn ω) (hK_nn ω)),
                Real.sq_sqrt (mul_nonneg (hμ_nn ω) (hQ_nn ω))]
            calc μ ω ^ 2 * M ω ^ 2
                ≤ μ ω ^ 2 * (K ω * Q ω) := mul_le_mul_of_nonneg_left (hMKQ ω) (sq_nonneg _)
              _ = μ ω * K ω * (μ ω * Q ω) := by ring
          exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  calc (∑ ω, μ ω * M ω) ^ 2 = |∑ ω, μ ω * M ω| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ ω, Real.sqrt (μ ω * K ω) * Real.sqrt (μ ω * Q ω)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ (∑ ω, Real.sqrt (μ ω * K ω) ^ 2) * (∑ ω, Real.sqrt (μ ω * Q ω) ^ 2) := hcs
    _ = (∑ ω, μ ω * K ω) * (∑ ω, μ ω * Q ω) := by
        congr 1
        · exact Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (mul_nonneg (hμ_nn ω) (hK_nn ω))
        · exact Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (mul_nonneg (hμ_nn ω) (hQ_nn ω))

/-! ### Amplification recursion (§3) -/

/-- Single amplification step from `proof.tex` §3:
if `0 ≤ z ≤ z' ≤ 1` and `z' - z ≥ 4 * z * (1 - z')`, then:
- if `z' ≤ 1/2`, then `3 * z ≤ z'`;
- if `1/2 ≤ z`, then `3 * (1 - z') ≤ 1 - z`;
- in the crossover case `z < 1/2 < z'`, `z' > 1/2` is already reached. -/
lemma amplification_step {z z' : ℝ} (hz0 : 0 ≤ z) (_hzz' : z ≤ z') (hz'1 : z' ≤ 1)
    (hstep : 4 * z * (1 - z') ≤ z' - z) :
    (z' ≤ 1 / 2 → 3 * z ≤ z') ∧ (1 / 2 ≤ z → 3 * (1 - z') ≤ 1 - z) := by
  constructor
  · intro hle; nlinarith
  · intro hge; nlinarith

/-- Iterated amplification bound (§3):
suppose `z : ℕ → ℝ` satisfies `0 < z 0`, `z j ≤ z (j + 1) ≤ 1`, and
`4 * z j * (1 - z (j + 1)) ≤ z (j + 1) - z j` for all `j`.
Then for any `k₁, k₂ : ℕ`:
if `3 ^ k₁ * z 0 ≥ 1/2`, then `1 - z (k₁ + k₂) ≤ (1/3) ^ k₂`!
(In fact `z k₁ ≥ 1/2`, and each of the next `k₂` steps multiplies `1 - z` by at most `1/3`!) -/
theorem amplification_iter (z : ℕ → ℝ) (hz0 : 0 < z 0)
    (hmono : ∀ j, z j ≤ z (j + 1)) (hle1 : ∀ j, z j ≤ 1)
    (hstep : ∀ j, 4 * z j * (1 - z (j + 1)) ≤ z (j + 1) - z j)
    (k₁ k₂ : ℕ) (hk₁ : (1 : ℝ) / 2 ≤ 3 ^ k₁ * z 0) :
    1 - z (k₁ + k₂) ≤ ((1 : ℝ) / 3) ^ k₂ := by
  have hz_nn : ∀ j, 0 ≤ z j := fun j => by
    induction j with
    | zero => exact hz0.le
    | succ j ih => exact ih.trans (hmono j)
  -- Phase 1: after `k₁` steps, `z k₁ ≥ 1/2`.
  have hhalf : (1 : ℝ) / 2 ≤ z k₁ := by
    have haux : ∀ j, (1 : ℝ) / 2 ≤ z j ∨ 3 ^ j * z 0 ≤ z j := by
      intro j; induction j with
      | zero => right; simp
      | succ j ih =>
        rcases ih with h | h
        · left; exact h.trans (hmono j)
        · by_cases hj1 : z (j + 1) ≤ 1 / 2
          · right
            have h3 := (amplification_step (hz_nn j) (hmono j) (hle1 (j + 1)) (hstep j)).1 hj1
            calc 3 ^ (j + 1) * z 0 = 3 * (3 ^ j * z 0) := by ring
              _ ≤ 3 * z j := mul_le_mul_of_nonneg_left h (by norm_num)
              _ ≤ z (j + 1) := h3
          · left; linarith
    rcases haux k₁ with h | h
    · exact h
    · exact hk₁.trans h
  -- Phase 2: after `k₂` more steps, `1 - z (k₁ + k₂) ≤ (1/3) ^ k₂`.
  induction k₂ with
  | zero => simp; linarith [hhalf]
  | succ k₂ ih =>
    have hge : (1 : ℝ) / 2 ≤ z (k₁ + k₂) := by
      have hinc : ∀ a b, a ≤ b → z a ≤ z b := fun a b hab => by
        induction hab with
        | refl => exact le_rfl
        | step _ ih' => exact ih'.trans (hmono _)
      exact hhalf.trans (hinc k₁ (k₁ + k₂) (Nat.le_add_right _ _))
    have h3 := (amplification_step (hz_nn (k₁ + k₂)) (hmono (k₁ + k₂))
      (hle1 (k₁ + k₂ + 1)) (hstep (k₁ + k₂))).2 hge
    calc 1 - z (k₁ + (k₂ + 1))
        = 1 - z (k₁ + k₂ + 1) := by ring_nf
      _ ≤ (1 / 3 : ℝ) * (1 - z (k₁ + k₂)) := by linarith [h3]
      _ ≤ (1 / 3 : ℝ) * ((1 / 3 : ℝ) ^ k₂) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ((1 : ℝ) / 3) ^ (k₂ + 1) := by ring

end FkSlab.FinGraph
