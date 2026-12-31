import FkSlab.Scalar
import FkSlab.Links

/-!
# Annular Local Estimate and Binary-Tree Recursion (§5)

This module formalizes the core finite-graph ingredients of Lemma `charge` (§5.1)
and the annular binary-tree recursion (§5.2):
1. `fk_var_le_sum_cov`: for any increasing Boolean event `g`, `Var(1_g) ≤ ∑_e Cov(1_g, ω_e)`.
2. `fk_charge_merger_variance`: if flipping any single edge increases `∑_i 1_{g_i}` by at most
   `C * Δf`, then `∑_i Var(1_{g_i}) ≤ C * ∑_e Cov(f, ω_e)`.
3. `fk_charge_density_ratio`: if `|compCount ξ₁ ω - compCount ξ₂ ω| ≤ k` for all `ω`, then
   `φ^{ξ₁}(A) ≤ q^{2k} * φ^{ξ₂}(A)` for every event `A` (giving `q^{4 #S} ≤ q^{32 D}` in §5.1).
4. `fk_charge_greedy_avoidance`: greedy grouping + FKG bound
   `μ(∀ y ∈ Y, ¬ hit y) ≥ (3/4) * (1/2)^(8 D)` from `proof.tex` §5.1.
5. `fk_charge_type_Y_bound`: direct application of `Scalar.jls_connection_ineq` (`\eqref{J}`)
   giving `ν(x ↔ Core) ≤ 4 * v / (c * u)`.
6. `fk_charge_type_x_bound`: FKG + Markov bound giving
   `ν(#{a ∈ T : a ↔ Y} ≥ (u/4) |T|) ≤ 16 * v / (c * u^2)`.
7. `annular_tree_recursion`: exact geometric solution of the §5.2 binary-tree recursion
   `Z_{j+1} ≤ (4/D)(1 + Z_j) + err`.
-/

namespace FkSlab.FinGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### Variance and merger-counting bounds (§5.1) -/

/-- For any increasing Boolean event `g`, `Var(1_g) ≤ ∑_e Cov(1_g, ω_e)`. -/
lemma fk_var_le_sum_cov (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q)
    {g : Config E → Bool}
    (hg_inc : ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → g ω₁ = true → g ω₂ = true) :
    G.fkVar ξ p q (fun ω => if g ω = true then 1 else 0) ≤
    ∑ e : E, G.fkCov ξ p q (fun ω => if g ω = true then 1 else 0) (fun ω => if ω e = true then 1 else 0) := by
  let fg : Config E → ℝ := fun ω => if g ω = true then 1 else 0
  have hfg_inc : IsIncreasing fg := fun ω₁ ω₂ hle => by
    dsimp only [fg]
    by_cases h1 : g ω₁ = true
    · rw [if_pos h1, if_pos (hg_inc ω₁ ω₂ hle h1)]
    · rw [if_neg h1]; split_ifs <;> norm_num
  -- `openCount - fg` is increasing because adding one edge increases `openCount` by 1 and `fg` by ≤ 1.
  have hdiff_inc : IsIncreasing (fun ω => (openCount ω : ℝ) - fg ω) := fun ω₁ ω₂ hle => by
    have hsub : Finset.univ.filter (fun e => ω₁ e = true) ⊆ Finset.univ.filter (fun e => ω₂ e = true) :=
      fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle e (Finset.mem_filter.mp he).2⟩
    have hcard : openCount ω₁ ≤ openCount ω₂ := Finset.card_le_card hsub
    by_cases heq : ω₁ = ω₂
    · subst heq; exact le_rfl
    · have hlt : openCount ω₁ < openCount ω₂ := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq_f => heq ?_⟩
        funext e
        have hmem := Finset.ext_iff.mp heq_f e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases h1 : ω₁ e <;> cases h2 : ω₂ e
        · rfl
        · exfalso; have := hmem.mpr h2; simp [h1] at this
        · exfalso; have := hmem.mp h1; simp [h2] at this
        · rfl
      have hcard_r : (openCount ω₁ : ℝ) + 1 ≤ (openCount ω₂ : ℝ) := by exact_mod_cast hlt
      have hfg_diff : fg ω₂ - fg ω₁ ≤ 1 := by
        dsimp only [fg]; split_ifs <;> norm_num
      linarith
  have hcov_nn := G.fk_fkg ξ hp0 hp1 hq hfg_inc hdiff_inc
  have hopen_eq : ∀ ω : Config E,
      (openCount ω : ℝ) = ∑ e : E, (if ω e = true then (1 : ℝ) else 0) := fun ω => by
    unfold openCount; simp [Finset.sum_boole]
  have hcov_open : G.fkCov ξ p q fg (fun ω => (openCount ω : ℝ)) =
      ∑ e : E, G.fkCov ξ p q fg (fun ω => if ω e = true then 1 else 0) := by
    unfold fkCov fkExpect
    have h1 : ∑ ω, G.fkProb ξ p q ω * (fg ω * (openCount ω : ℝ)) =
        ∑ e : E, ∑ ω, G.fkProb ξ p q ω * (fg ω * if ω e = true then 1 else 0) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← hopen_eq ω]
    have h2 : ∑ ω, G.fkProb ξ p q ω * (openCount ω : ℝ) =
        ∑ e : E, ∑ ω, G.fkProb ξ p q ω * if ω e = true then 1 else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← Finset.mul_sum, ← hopen_eq ω]
    rw [Finset.sum_sub_distrib, h1, ← Finset.mul_sum, h2]
  have hcov_sub : G.fkCov ξ p q fg (fun ω => (openCount ω : ℝ) - fg ω) =
      G.fkCov ξ p q fg (fun ω => (openCount ω : ℝ)) - G.fkVar ξ p q fg := by
    unfold fkVar fkCov fkExpect
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hcov_sub, hcov_open] at hcov_nn
  linarith

/-- Merger-counting variance bound (§5.1):
if `g_i` (`i ∈ I`) are increasing Boolean events and `C * f - ∑_i 1_{g_i}` is increasing, then
`∑_{i ∈ I} Var(1_{g_i}) ≤ C * ∑_e Cov(f, ω_e)`. -/
theorem fk_charge_merger_variance {ι : Type*} (G : FinGraph V E) (ξ : Setoid V) {p q C : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q)
    (I : Finset ι) (g : ι → Config E → Bool) (f : Config E → ℝ)
    (hg_inc : ∀ i ∈ I, ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → g i ω₁ = true → g i ω₂ = true)
    (hdiff_inc : IsIncreasing (fun ω => C * f ω - ∑ i ∈ I, if g i ω = true then (1 : ℝ) else 0)) :
    ∑ i ∈ I, G.fkVar ξ p q (fun ω => if g i ω = true then 1 else 0) ≤
    C * ∑ e : E, G.fkCov ξ p q f (fun ω => if ω e = true then 1 else 0) := by
  have hstep1 : ∑ i ∈ I, G.fkVar ξ p q (fun ω => if g i ω = true then 1 else 0) ≤
      ∑ i ∈ I, ∑ e : E, G.fkCov ξ p q (fun ω => if g i ω = true then 1 else 0)
        (fun ω => if ω e = true then 1 else 0) :=
    Finset.sum_le_sum fun i hi => G.fk_var_le_sum_cov ξ hp0 hp1 hq (hg_inc i hi)
  have hstep2 : ∀ e : E,
      ∑ i ∈ I, G.fkCov ξ p q (fun ω => if g i ω = true then 1 else 0)
        (fun ω => if ω e = true then 1 else 0) ≤
      C * G.fkCov ξ p q f (fun ω => if ω e = true then 1 else 0) := by
    intro e
    have he_inc : IsIncreasing (fun ω => if ω e = true then (1 : ℝ) else 0) := fun ω₁ ω₂ hle => by
      dsimp only
      by_cases h1 : ω₁ e = true
      · rw [if_pos h1, if_pos (hle e h1)]
      · rw [if_neg h1]; split_ifs <;> norm_num
    have hcov_nn := G.fk_fkg ξ hp0 hp1 hq hdiff_inc he_inc
    have hlin : G.fkCov ξ p q (fun ω => C * f ω - ∑ i ∈ I, if g i ω = true then (1 : ℝ) else 0)
          (fun ω => if ω e = true then 1 else 0) =
        C * G.fkCov ξ p q f (fun ω => if ω e = true then 1 else 0) -
        ∑ i ∈ I, G.fkCov ξ p q (fun ω => if g i ω = true then 1 else 0)
          (fun ω => if ω e = true then 1 else 0) := by
      unfold fkCov fkExpect
      have h1 : ∑ ω, G.fkProb ξ p q ω * ((C * f ω - ∑ i ∈ I, if g i ω = true then 1 else 0) *
            if ω e = true then 1 else 0) =
          C * (∑ ω, G.fkProb ξ p q ω * (f ω * if ω e = true then 1 else 0)) -
          ∑ i ∈ I, ∑ ω, G.fkProb ξ p q ω * ((if g i ω = true then 1 else 0) * if ω e = true then 1 else 0) := by
        calc _ = ∑ ω, (C * (G.fkProb ξ p q ω * (f ω * if ω e = true then 1 else 0)) -
                  ∑ i ∈ I, G.fkProb ξ p q ω * ((if g i ω = true then 1 else 0) * if ω e = true then 1 else 0)) :=
              Finset.sum_congr rfl fun ω _ => by
                rw [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]; ring
          _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
      have h2 : ∑ ω, G.fkProb ξ p q ω * (C * f ω - ∑ i ∈ I, if g i ω = true then 1 else 0) =
          C * (∑ ω, G.fkProb ξ p q ω * f ω) -
          ∑ i ∈ I, ∑ ω, G.fkProb ξ p q ω * (if g i ω = true then 1 else 0) := by
        calc _ = ∑ ω, (C * (G.fkProb ξ p q ω * f ω) -
                  ∑ i ∈ I, G.fkProb ξ p q ω * (if g i ω = true then 1 else 0)) :=
              Finset.sum_congr rfl fun ω _ => by
                rw [mul_sub, Finset.mul_sum]; ring
          _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
      rw [h1, h2, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]; ring
    linarith [hcov_nn, hlin]
  calc ∑ i ∈ I, G.fkVar ξ p q (fun ω => if g i ω = true then 1 else 0)
      ≤ ∑ i ∈ I, ∑ e : E, G.fkCov ξ p q (fun ω => if g i ω = true then 1 else 0)
          (fun ω => if ω e = true then 1 else 0) := hstep1
    _ = ∑ e : E, ∑ i ∈ I, G.fkCov ξ p q (fun ω => if g i ω = true then 1 else 0)
          (fun ω => if ω e = true then 1 else 0) := Finset.sum_comm
    _ ≤ ∑ e : E, C * G.fkCov ξ p q f (fun ω => if ω e = true then 1 else 0) :=
        Finset.sum_le_sum fun e _ => hstep2 e
    _ = C * ∑ e : E, G.fkCov ξ p q f (fun ω => if ω e = true then 1 else 0) :=
        (Finset.mul_sum _ _ _).symm

/-! ### Density ratio bound (§5.1) -/

/-- If two boundary partitions `ξ₁, ξ₂` differ in component count by at most `k` on every
configuration, then their FK event probabilities differ by at most a factor `q^{2k}`.
In §5.1, `k = 2 * #S ≤ 16 * D` yields the density ratio bound `q^{4 * #S} ≤ q^{32 * D}`. -/
theorem fk_charge_density_ratio (G : FinGraph V E) {ξ₁ ξ₂ : Setoid V} {p q : ℝ} {k : ℕ}
    (h12 : ∀ ω : Config E, G.compCount ξ₁ ω ≤ G.compCount ξ₂ ω + k)
    (h21 : ∀ ω : Config E, G.compCount ξ₂ ω ≤ G.compCount ξ₁ ω + k)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q)
    (A : Config E → Prop) [DecidablePred A] :
    G.fkEventProb ξ₁ p q A ≤ q ^ (2 * k) * G.fkEventProb ξ₂ p q A := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hw12 : ∀ ω : Config E, G.fkWeight ξ₁ p q ω ≤ q ^ k * G.fkWeight ξ₂ p q ω := fun ω => by
    unfold fkWeight
    have hpow : q ^ G.compCount ξ₁ ω ≤ q ^ k * q ^ G.compCount ξ₂ ω := by
      rw [← pow_add]; exact pow_le_pow_right₀ hq (by have := h12 ω; omega)
    have hnn : 0 ≤ p ^ openCount ω * (1 - p) ^ closedCount ω :=
      mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)
    calc _ ≤ p ^ openCount ω * (1 - p) ^ closedCount ω * (q ^ k * q ^ G.compCount ξ₂ ω) :=
          mul_le_mul_of_nonneg_left hpow hnn
      _ = _ := by ring
  have hw21 : ∀ ω : Config E, G.fkWeight ξ₂ p q ω ≤ q ^ k * G.fkWeight ξ₁ p q ω := fun ω => by
    unfold fkWeight
    have hpow : q ^ G.compCount ξ₂ ω ≤ q ^ k * q ^ G.compCount ξ₁ ω := by
      rw [← pow_add]; exact pow_le_pow_right₀ hq (by have := h21 ω; omega)
    have hnn : 0 ≤ p ^ openCount ω * (1 - p) ^ closedCount ω :=
      mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)
    calc _ ≤ p ^ openCount ω * (1 - p) ^ closedCount ω * (q ^ k * q ^ G.compCount ξ₁ ω) :=
          mul_le_mul_of_nonneg_left hpow hnn
      _ = _ := by ring
  have hZ1_pos : 0 < G.fkZ ξ₁ p q := G.fkZ_pos_of_Icc ξ₁ hp0 hp1 hq0
  have hZ2_pos : 0 < G.fkZ ξ₂ p q := G.fkZ_pos_of_Icc ξ₂ hp0 hp1 hq0
  have hZ21 : G.fkZ ξ₂ p q ≤ q ^ k * G.fkZ ξ₁ p q := by
    unfold fkZ; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun ω _ => hw21 ω
  have hpt : ∀ ω : Config E, G.fkProb ξ₁ p q ω ≤ q ^ (2 * k) * G.fkProb ξ₂ p q ω := fun ω => by
    unfold fkProb
    rw [mul_div_assoc', div_le_div_iff₀ hZ1_pos hZ2_pos]
    calc G.fkWeight ξ₁ p q ω * G.fkZ ξ₂ p q
        ≤ (q ^ k * G.fkWeight ξ₂ p q ω) * (q ^ k * G.fkZ ξ₁ p q) :=
          mul_le_mul (hw12 ω) hZ21 hZ2_pos.le (mul_nonneg (pow_nonneg hq0.le k)
            (G.fkWeight_nonneg ξ₂ hp0 hp1 hq0.le ω))
      _ = q ^ (2 * k) * G.fkWeight ξ₂ p q ω * G.fkZ ξ₁ p q := by
          rw [two_mul, pow_add]; ring
  unfold fkEventProb
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hA : A ω
  · rw [if_pos hA, if_pos hA]; exact hpt ω
  · rw [if_neg hA, if_neg hA, mul_zero]

/-! ### Greedy avoidance bound via FKG (§5.1) -/

/-- FKG product lower bound for a finite family of decreasing events. -/
lemma fk_fkg_inter_dec {ι : Type*} [DecidableEq ι] (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q)
    (s : Finset ι) (B : ι → Config E → Prop) [∀ i, DecidablePred (B i)]
    (hB_dec : ∀ i ∈ s, ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → B i ω₂ → B i ω₁) :
    ∏ i ∈ s, G.fkEventProb ξ p q (B i) ≤
    G.fkEventProb ξ p q (fun ω => ∀ i ∈ s, B i ω) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true]
    unfold fkEventProb; simp [G.sum_fkProb_eq_one ξ hp0 hp1 hq0]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dec := hB_dec a (Finset.mem_insert_self a s)
    have hs_dec : ∀ i ∈ s, ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → B i ω₂ → B i ω₁ :=
      fun i hi => hB_dec i (Finset.mem_insert_of_mem hi)
    have h1 := ih hs_dec
    have hP_nn : 0 ≤ G.fkEventProb ξ p q (B a) :=
      Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact G.fkProb_nonneg ξ hp0 hp1 hq0 ω; exact le_rfl]
    -- Apply FKG to the two increasing indicators `1 - 1_{B a}` and `1 - 1_{∀ i ∈ s, B i}`:
    -- `Cov(1 - 1_A, 1 - 1_C) = Cov(1_A, 1_C) ≥ 0`.
    let fA : Config E → ℝ := fun ω => if B a ω then 0 else 1
    let fC : Config E → ℝ := fun ω => if ∀ i ∈ s, B i ω then 0 else 1
    have hfA_inc : IsIncreasing fA := fun ω₁ ω₂ hle => by
      dsimp only [fA]
      by_cases h2 : B a ω₂
      · rw [if_pos h2, if_pos (ha_dec ω₁ ω₂ hle h2)]
      · rw [if_neg h2]; split_ifs <;> norm_num
    have hfC_inc : IsIncreasing fC := fun ω₁ ω₂ hle => by
      dsimp only [fC]
      by_cases h2 : ∀ i ∈ s, B i ω₂
      · rw [if_pos h2, if_pos (fun i hi => hs_dec i hi ω₁ ω₂ hle (h2 i hi))]
      · rw [if_neg h2]; split_ifs <;> norm_num
    have hcov := G.fk_fkg ξ hp0 hp1 hq hfA_inc hfC_inc
    have hEA : G.fkExpect ξ p q fA = 1 - G.fkEventProb ξ p q (B a) := by
      unfold fkExpect fkEventProb
      have h1_sum := G.sum_fkProb_eq_one ξ hp0 hp1 hq0
      have : (∑ ω, G.fkProb ξ p q ω * fA ω) + (∑ ω, if B a ω then G.fkProb ξ p q ω else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← h1_sum]; exact Finset.sum_congr rfl fun ω _ => by
          dsimp only [fA]; by_cases h : B a ω
          · rw [if_pos h, if_pos h, mul_zero, zero_add]
          · rw [if_neg h, if_neg h, mul_one, add_zero]
      have heq_B : (∑ ω, if B a ω then G.fkProb ξ p q ω else 0) =
          G.fkEventProb ξ p q (B a) := by
        unfold fkEventProb; exact Finset.sum_congr rfl fun ω _ => by congr 1
      unfold fkEventProb at heq_B; linarith [this, heq_B]
    have hEC : G.fkExpect ξ p q fC = 1 - G.fkEventProb ξ p q (fun ω => ∀ i ∈ s, B i ω) := by
      unfold fkExpect fkEventProb
      have h1_sum := G.sum_fkProb_eq_one ξ hp0 hp1 hq0
      have : (∑ ω, G.fkProb ξ p q ω * fC ω) + (∑ ω, if ∀ i ∈ s, B i ω then G.fkProb ξ p q ω else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← h1_sum]; exact Finset.sum_congr rfl fun ω _ => by
          dsimp only [fC]; by_cases h : ∀ i ∈ s, B i ω
          · rw [if_pos h, if_pos h, mul_zero, zero_add]
          · rw [if_neg h, if_neg h, mul_one, add_zero]
      have heq_C : (∑ ω, if ∀ i ∈ s, B i ω then G.fkProb ξ p q ω else 0) =
          G.fkEventProb ξ p q (fun ω => ∀ i ∈ s, B i ω) := by
        unfold fkEventProb; exact Finset.sum_congr rfl fun ω _ => by congr 1
      unfold fkEventProb at heq_C; linarith [this, heq_C]
    have hEAC : G.fkExpect ξ p q (fun ω => fA ω * fC ω) =
        1 - G.fkEventProb ξ p q (B a) - G.fkEventProb ξ p q (fun ω => ∀ i ∈ s, B i ω) +
        G.fkEventProb ξ p q (fun ω => ∀ i ∈ insert a s, B i ω) := by
      unfold fkExpect fkEventProb
      have h1_sum := G.sum_fkProb_eq_one ξ hp0 hp1 hq0
      have hpt : ∀ ω : Config E,
          G.fkProb ξ p q ω * (fA ω * fC ω) =
          G.fkProb ξ p q ω - (if B a ω then G.fkProb ξ p q ω else 0) -
            (if ∀ i ∈ s, B i ω then G.fkProb ξ p q ω else 0) +
            (if ∀ i ∈ insert a s, B i ω then G.fkProb ξ p q ω else 0) := fun ω => by
        dsimp only [fA, fC]
        by_cases h1 : B a ω <;> by_cases h2 : ∀ i ∈ s, B i ω
        · have hins : ∀ i ∈ insert a s, B i ω := fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hm <;> [exact h1; exact h2 i hm]
          rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2, if_pos hins]; ring
        · have hins : ¬ ∀ i ∈ insert a s, B i ω := fun h => h2 fun i hi => h i (Finset.mem_insert_of_mem hi)
          rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, if_neg hins]; ring
        · have hins : ¬ ∀ i ∈ insert a s, B i ω := fun h => h1 (h a (Finset.mem_insert_self a s))
          rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_neg hins]; ring
        · have hins : ¬ ∀ i ∈ insert a s, B i ω := fun h => h1 (h a (Finset.mem_insert_self a s))
          rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_neg hins]; ring
      calc (∑ ω, G.fkProb ξ p q ω * (fA ω * fC ω))
          = ∑ ω, (G.fkProb ξ p q ω - (if B a ω then G.fkProb ξ p q ω else 0) -
              (if ∀ i ∈ s, B i ω then G.fkProb ξ p q ω else 0) +
              (if ∀ i ∈ insert a s, B i ω then G.fkProb ξ p q ω else 0)) :=
            Finset.sum_congr rfl fun ω _ => hpt ω
        _ = (∑ ω, G.fkProb ξ p q ω) - (∑ ω, if B a ω then G.fkProb ξ p q ω else 0) -
              (∑ ω, if ∀ i ∈ s, B i ω then G.fkProb ξ p q ω else 0) +
              (∑ ω, if ∀ i ∈ insert a s, B i ω then G.fkProb ξ p q ω else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        _ = 1 - (∑ ω, if B a ω then G.fkProb ξ p q ω else 0) -
              (∑ ω, if ∀ i ∈ s, B i ω then G.fkProb ξ p q ω else 0) +
              (∑ ω, if ∀ i ∈ insert a s, B i ω then G.fkProb ξ p q ω else 0) := by rw [h1_sum]
        _ = _ := by
            refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) ?_) ?_
            · exact Finset.sum_congr rfl fun ω _ => by congr 1
            · exact Finset.sum_congr rfl fun ω _ => by congr 1
            · exact Finset.sum_congr rfl fun ω _ => by congr 1
    have hfk_inter : G.fkEventProb ξ p q (B a) * G.fkEventProb ξ p q (fun ω => ∀ i ∈ s, B i ω) ≤
        G.fkEventProb ξ p q (fun ω => ∀ i ∈ insert a s, B i ω) := by
      unfold fkCov at hcov; rw [hEA, hEC, hEAC] at hcov; linarith
    exact (mul_le_mul_of_nonneg_left h1 hP_nn).trans hfk_inter

/-- Greedy grouping + FKG avoidance bound from `proof.tex` §5.1:
given a finite set `Y` of labels with increasing hit events `hit y` (`μ(hit y) < 1/4` for all `y`),
suppose every partition of `Y` into disjoint complete groups `G_j` with `1/4 ≤ μ(∃ y ∈ G_j, hit y)`
has at most `M` complete groups (in §5.1, `M = 8 * D`).
Then `μ(∀ y ∈ Y, ¬ hit y) ≥ (3/4) * (1/2)^M`. -/
theorem fk_charge_greedy_avoidance {ι : Type*} [DecidableEq ι] (G : FinGraph V E) (ξ : Setoid V)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q)
    (Y : Finset ι) (hit : ι → Config E → Prop) [∀ y, DecidablePred (hit y)]
    (hhit_inc : ∀ y ∈ Y, ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → hit y ω₁ → hit y ω₂)
    (hsingle : ∀ y ∈ Y, G.fkEventProb ξ p q (hit y) < 1 / 4)
    {M : ℕ}
    (hmax_groups : ∀ (groups : List (Finset ι)),
      (∀ g ∈ groups, g ⊆ Y) →
      groups.Pairwise Disjoint →
      (∀ g ∈ groups, (1 : ℝ) / 4 ≤ G.fkEventProb ξ p q (fun ω => ∃ y ∈ g, hit y ω)) →
      groups.length ≤ M) :
    (3 : ℝ) / 4 * ((1 : ℝ) / 2) ^ M ≤ G.fkEventProb ξ p q (fun ω => ∀ y ∈ Y, ¬ hit y ω) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hsubadd : ∀ (g : Finset ι) (y : ι),
      G.fkEventProb ξ p q (fun ω => ∃ z ∈ insert y g, hit z ω) ≤
      G.fkEventProb ξ p q (fun ω => ∃ z ∈ g, hit z ω) + G.fkEventProb ξ p q (hit y) := by
    intro g y; unfold fkEventProb; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hnn := G.fkProb_nonneg ξ hp0 hp1 hq0 ω
    by_cases h1 : ∃ z ∈ g, hit z ω <;> by_cases h2 : hit y ω
    · have hins : ∃ z ∈ insert y g, hit z ω := ⟨y, Finset.mem_insert_self _ _, h2⟩
      simp [h1, h2, hins]; linarith
    · have hins : ∃ z ∈ insert y g, hit z ω := by
        obtain ⟨z, hz, hhz⟩ := h1; exact ⟨z, Finset.mem_insert_of_mem hz, hhz⟩
      simp [h1, h2, hins]
    · have hins : ∃ z ∈ insert y g, hit z ω := ⟨y, Finset.mem_insert_self _ _, h2⟩
      simp [h1, h2, hins]
    · have hins : ¬ ∃ z ∈ insert y g, hit z ω := by
        rintro ⟨z, hz, hhz⟩
        rcases Finset.mem_insert.mp hz with rfl | hzg
        · exact h2 hhz
        · exact h1 ⟨z, hzg, hhz⟩
      simp [h1, h2, hins]
  -- Helper: extract one minimal group of probability in `[1/4, 1/2)` from any subset `R ⊆ Y`
  -- whenever `P(hit R) ≥ 1/4`.
  have hextract : ∀ (R : Finset ι), R ⊆ Y →
      (1 : ℝ) / 4 ≤ G.fkEventProb ξ p q (fun ω => ∃ y ∈ R, hit y ω) →
      ∃ g ⊆ R, (1 : ℝ) / 4 ≤ G.fkEventProb ξ p q (fun ω => ∃ y ∈ g, hit y ω) ∧
               G.fkEventProb ξ p q (fun ω => ∃ y ∈ g, hit y ω) < 1 / 2 := by
    intro R hRY hRge
    induction R using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, false_and, exists_false] at hRge
      have : G.fkEventProb ξ p q (fun _ => False) = 0 := by unfold fkEventProb; simp
      linarith
    | @insert y R' hy ih =>
      by_cases hR'ge : (1 : ℝ) / 4 ≤ G.fkEventProb ξ p q (fun ω => ∃ z ∈ R', hit z ω)
      · obtain ⟨g, hgR', hg1, hg2⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hRY) hR'ge
        exact ⟨g, hgR'.trans (Finset.subset_insert _ _), hg1, hg2⟩
      · refine ⟨insert y R', Finset.Subset.refl _, hRge, ?_⟩
        have h1 := hsubadd R' y
        have h2 := hsingle y (hRY (Finset.mem_insert_self y R'))
        linarith
  -- Greedily build a partition of `Y` into `groups` (each in `[1/4, 1/2)`) plus a remainder `rem` (`< 1/4`).
  have hpart : ∀ (R : Finset ι), R ⊆ Y →
      ∃ (groups : List (Finset ι)) (rem : Finset ι),
        (∀ g ∈ groups, g ⊆ R) ∧
        rem ⊆ R ∧
        groups.Pairwise Disjoint ∧
        (∀ g ∈ groups, Disjoint g rem) ∧
        (∀ z ∈ R, z ∈ rem ∨ ∃ g ∈ groups, z ∈ g) ∧
        (∀ g ∈ groups, (1 : ℝ) / 4 ≤ G.fkEventProb ξ p q (fun ω => ∃ y ∈ g, hit y ω) ∧
                       G.fkEventProb ξ p q (fun ω => ∃ y ∈ g, hit y ω) < 1 / 2) ∧
        G.fkEventProb ξ p q (fun ω => ∃ y ∈ rem, hit y ω) < 1 / 4 := by
    intro R
    induction hcard : R.card using Nat.strong_induction_on generalizing R with
    | ind n ih =>
      intro hRY
      by_cases hge : (1 : ℝ) / 4 ≤ G.fkEventProb ξ p q (fun ω => ∃ y ∈ R, hit y ω)
      · obtain ⟨g, hgR, hg1, hg2⟩ := hextract R hRY hge
        have hg_ne : g.Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; subst he
          simp only [Finset.notMem_empty, false_and, exists_false] at hg1
          have : G.fkEventProb ξ p q (fun _ => False) = 0 := by unfold fkEventProb; simp
          linarith
        let R' := R \ g
        have hlt : R'.card < n := by
          rw [← hcard]; exact Finset.card_lt_card (Finset.sdiff_ssubset hgR hg_ne)
        have hR'Y : R' ⊆ Y := Finset.sdiff_subset.trans hRY
        obtain ⟨gs, rem, hgsR', hremR', hpd, hgrem, hcov, hgsb, hremb⟩ := ih R'.card hlt R' rfl hR'Y
        refine ⟨g :: gs, rem, ?_, hremR'.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_, hremb⟩
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hxm
          · exact hgR
          · exact (hgsR' x hxm).trans Finset.sdiff_subset
        · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hpd⟩
          exact Disjoint.mono_right (hgsR' x hx) disjoint_sdiff_self_right
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hxm
          · exact Disjoint.mono_right hremR' disjoint_sdiff_self_right
          · exact hgrem x hxm
        · intro z hzR
          by_cases hzg : z ∈ g
          · exact Or.inr ⟨g, List.mem_cons_self, hzg⟩
          · rcases hcov z (Finset.mem_sdiff.mpr ⟨hzR, hzg⟩) with hr | ⟨x, hx, hzx⟩
            · exact Or.inl hr
            · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hzx⟩
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hxm
          · exact ⟨hg1, hg2⟩
          · exact hgsb x hxm
      · exact ⟨[], R, fun _ h => (List.not_mem_nil h).elim, Finset.Subset.refl _,
          List.Pairwise.nil, fun _ h => (List.not_mem_nil h).elim,
          fun z hz => Or.inl hz, fun _ h => (List.not_mem_nil h).elim, lt_of_not_ge hge⟩
  obtain ⟨groups, rem, hgsY, hremY, hpd, _, hcov, hgsb, hremb⟩ := hpart Y (Finset.Subset.refl _)
  have hlen : groups.length ≤ M :=
    hmax_groups groups hgsY hpd fun g hg => (hgsb g hg).1
  -- Apply FKG to `rem` and all groups in `groups` indexed by `Fin groups.length`.
  let allGroups : Fin (groups.length + 1) → Finset ι :=
    fun i => if h : i.val < groups.length then groups[i.val]'h else rem
  let B (i : Fin (groups.length + 1)) (ω : Config E) : Prop := ∀ y ∈ allGroups i, ¬ hit y ω
  have hB_dec : ∀ i ∈ (Finset.univ : Finset (Fin (groups.length + 1))),
      ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → B i ω₂ → B i ω₁ := by
    intro i _ ω₁ ω₂ hle h2 y hy h1
    have hyY : y ∈ Y := by
      dsimp only [allGroups] at hy; split_ifs at hy with hi
      · exact hgsY (groups[i.val]'hi) (List.getElem_mem hi) hy
      · exact hremY hy
    exact h2 y hy (hhit_inc y hyY ω₁ ω₂ hle h1)
  have hfkg := G.fk_fkg_inter_dec ξ hp0 hp1 hq Finset.univ B hB_dec
  have hcomp : ∀ g : Finset ι,
      G.fkEventProb ξ p q (fun ω => ∀ y ∈ g, ¬ hit y ω) =
      1 - G.fkEventProb ξ p q (fun ω => ∃ y ∈ g, hit y ω) := by
    intro g; unfold fkEventProb
    have h1 := G.sum_fkProb_eq_one ξ hp0 hp1 hq0
    have hsum : (∑ ω, @ite ℝ (∀ y ∈ g, ¬ hit y ω) (Classical.propDecidable _) (G.fkProb ξ p q ω) 0) +
        (∑ ω, @ite ℝ (∃ y ∈ g, hit y ω) (Classical.propDecidable _) (G.fkProb ξ p q ω) 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← h1]; refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : ∃ y ∈ g, hit y ω
      · have hn : ¬ ∀ y ∈ g, ¬ hit y ω := fun ha => by obtain ⟨y, hy, hhy⟩ := h; exact ha y hy hhy
        rw [if_neg hn, if_pos h, zero_add]
      · have ha : ∀ y ∈ g, ¬ hit y ω := fun y hy hhy => h ⟨y, hy, hhy⟩
        rw [if_pos ha, if_neg h, add_zero]
    have heq1 : (∑ ω, @ite ℝ (∀ y ∈ g, ¬ hit y ω) (Classical.propDecidable _) (G.fkProb ξ p q ω) 0) =
        ∑ ω, if ∀ y ∈ g, ¬ hit y ω then G.fkProb ξ p q ω else 0 :=
      Finset.sum_congr rfl fun ω _ => by congr 1
    have heq2 : (∑ ω, @ite ℝ (∃ y ∈ g, hit y ω) (Classical.propDecidable _) (G.fkProb ξ p q ω) 0) =
        ∑ ω, if ∃ y ∈ g, hit y ω then G.fkProb ξ p q ω else 0 :=
      Finset.sum_congr rfl fun ω _ => by congr 1
    linarith [hsum, heq1, heq2]
  have hprod_ge : (3 : ℝ) / 4 * ((1 : ℝ) / 2) ^ M ≤ ∏ i : Fin (groups.length + 1), G.fkEventProb ξ p q (B i) := by
    rw [Fin.prod_univ_castSucc]
    have hlast : (3 : ℝ) / 4 ≤ G.fkEventProb ξ p q (B (Fin.last groups.length)) := by
      have hlast_eq : allGroups (Fin.last groups.length) = rem := by
        dsimp only [allGroups]; simp
      have hB_eq : B (Fin.last groups.length) = fun ω => ∀ y ∈ rem, ¬ hit y ω := by
        funext ω; dsimp only [B]; rw [hlast_eq]
      rw [hB_eq, hcomp rem]; linarith [hremb]
    have hpref : ((1 : ℝ) / 2) ^ groups.length ≤
        ∏ i : Fin groups.length, G.fkEventProb ξ p q (B i.castSucc) := by
      calc ((1 : ℝ) / 2) ^ groups.length
          = ∏ _i : Fin groups.length, ((1 : ℝ) / 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin groups.length, G.fkEventProb ξ p q (B i.castSucc) := by
            have hprod_ind : ∀ (s : Finset (Fin groups.length)),
                (∏ _i ∈ s, ((1 : ℝ) / 2)) ≤ ∏ i ∈ s, G.fkEventProb ξ p q (B i.castSucc) := by
              intro s; induction s using Finset.induction_on with
              | empty => simp
              | @insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                have hga : allGroups a.castSucc = groups[a.val]'a.isLt := by
                  dsimp only [allGroups]; simp [Fin.val_castSucc, a.isLt]
                have ha_le : (1 : ℝ) / 2 ≤ G.fkEventProb ξ p q (B a.castSucc) := by
                  dsimp only [B]; rw [hga, hcomp]; linarith [(hgsb _ (List.getElem_mem a.isLt)).2]
                exact mul_le_mul ha_le ih (by positivity) (le_trans (by norm_num) ha_le)
            exact hprod_ind Finset.univ
    have hpow_le : ((1 : ℝ) / 2) ^ M ≤ ((1 : ℝ) / 2) ^ groups.length :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
    calc (3 : ℝ) / 4 * ((1 : ℝ) / 2) ^ M
        ≤ ((1 : ℝ) / 2) ^ groups.length * ((3 : ℝ) / 4) := by linarith [hpow_le]
      _ ≤ (∏ i : Fin groups.length, G.fkEventProb ξ p q (B i.castSucc)) *
            G.fkEventProb ξ p q (B (Fin.last groups.length)) :=
          mul_le_mul hpref hlast (by norm_num)
            (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun ω _ => by
              split_ifs <;> [exact G.fkProb_nonneg ξ hp0 hp1 hq0 ω; exact le_rfl])
  have hevent_eq : G.fkEventProb ξ p q (fun ω => ∀ i ∈ (Finset.univ : Finset (Fin (groups.length + 1))), B i ω) ≤
      G.fkEventProb ξ p q (fun ω => ∀ y ∈ Y, ¬ hit y ω) := by
    unfold fkEventProb
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : ∀ i ∈ (Finset.univ : Finset (Fin (groups.length + 1))), B i ω
    · rw [if_pos h, if_pos fun y hy => by
        rcases hcov y hy with hrem | ⟨g, hg, hyg⟩
        · have := h (Fin.last groups.length) (Finset.mem_univ _)
          have hlast_eq : allGroups (Fin.last groups.length) = rem := by dsimp only [allGroups]; simp
          dsimp only [B] at this; rw [hlast_eq] at this
          exact this y hrem
        · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hg
          have := h ⟨k, Nat.lt_succ_of_lt hk⟩ (Finset.mem_univ _)
          dsimp only [B, allGroups] at this; rw [dif_pos hk] at this
          exact this y (hkeq ▸ hyg)]
    · rw [if_neg h]; split_ifs <;> [exact G.fkProb_nonneg ξ hp0 hp1 hq0 ω; exact le_rfl]
  exact hprod_ge.trans (hfkg.trans hevent_eq)

/-! ### Type Y and Type x bounds (§5.1) using `jls_connection_ineq` -/

/-- Type Y bound from `proof.tex` §5.1 (direct application of `jls_connection_ineq`, `\eqref{J}`):
in a free finite FK graph (the quotient law `ν` with `S` contracted to `x`), if every vertex
`a ∈ Core` satisfies `ν(a ↔ Y) ≥ c * u / 4`, then `ν(x ↔ Core) ≤ 4 * ν(x ↔ Y) / (c * u)`. -/
theorem fk_charge_type_Y_bound (G : FinGraph V E) {p q c u : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q)
    (hc : 0 < c) (hu : 0 < u)
    (x : V) (Core Y : Finset V) (hCore : Core.Nonempty) (hY : Y.Nonempty)
    (hlink : ∀ a ∈ Core, c * u / 4 ≤ G.fkEventProb freePartition p q (fun ω => G.connToSet ω a Y)) :
    G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Core) ≤
    4 * G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Y) / (c * u) := by
  have hmin : c * u / 4 ≤
      Core.inf' hCore (fun a => G.fkEventProb freePartition p q (fun ω => G.connToSet ω a Y)) :=
    (Finset.le_inf'_iff hCore _).mpr hlink
  have hjls := G.jls_connection_ineq hp0 hp1 hq x hCore hY
  have hcu_pos : 0 < c * u := mul_pos hc hu
  have hPx_nn : 0 ≤ G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Core) :=
    Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact G.fkProb_nonneg freePartition hp0 hp1 (lt_of_lt_of_le one_pos hq) ω; exact le_rfl]
  have hmul : (c * u / 4) * G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Core) ≤
      G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Y) := by
    calc (c * u / 4) * G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Core)
        ≤ G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Core) *
            Core.inf' hCore (fun a => G.fkEventProb freePartition p q (fun ω => G.connToSet ω a Y)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmin hPx_nn
      _ ≤ G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Y) := hjls
  rw [le_div_iff₀ hcu_pos]; linarith

open Classical in
/-- Type x bound from `proof.tex` §5.1 (FKG + Markov):
if every site `a ∈ T` satisfies `ν(a ↔ x) ≥ c * u / 4`, then
`ν(#{a ∈ T : a ↔ Y} ≥ (u / 4) * |T|) ≤ 16 * ν(x ↔ Y) / (c * u^2)`. -/
theorem fk_charge_type_x_bound (G : FinGraph V E) {p q c u : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q)
    (hc : 0 < c) (hu : 0 < u)
    (x : V) (T Y : Finset V) (hT : T.Nonempty)
    (hlink : ∀ a ∈ T, c * u / 4 ≤ G.fkEventProb freePartition p q (fun ω => G.connToSet ω a {x})) :
    G.fkEventProb freePartition p q
      (fun ω => u / 4 * (T.card : ℝ) ≤ ((T.filter (fun a => G.connToSet ω a Y)).card : ℝ)) ≤
    16 * G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Y) / (c * u ^ 2) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hconn_mono : ∀ {ω₁ ω₂ : Config E} {a b : V},
      ω₁ ≤ ω₂ → G.connRel freePartition ω₁ a b → G.connRel freePartition ω₂ a b := by
    intro ω₁ ω₂ a b hle hrel
    induction hrel with
    | rel u v huv =>
      rcases huv with hf | ⟨e, he, h⟩
      · exact Relation.EqvGen.rel u v (Or.inl hf)
      · exact Relation.EqvGen.rel u v (Or.inr ⟨e, hle e he, h⟩)
    | refl u => exact Relation.EqvGen.refl u
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  -- FKG: for each `a ∈ T`, `ν(a ↔ x) * ν(a ↔ Y) ≤ ν(x ↔ Y)`.
  have hpt : ∀ a ∈ T,
      G.fkEventProb freePartition p q (fun ω => G.connToSet ω a Y) ≤
      4 * G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Y) / (c * u) := by
    intro a ha
    have h1_inc : IsIncreasing (fun ω => if G.connToSet ω a {x} then (1 : ℝ) else 0) :=
      fun ω₁ ω₂ hle => by
        dsimp only
        by_cases h : G.connToSet ω₁ a {x}
        · obtain ⟨z, hz, hrel⟩ := h
          have h2 : G.connToSet ω₂ a {x} := ⟨z, hz, hconn_mono hle hrel⟩
          rw [if_pos ⟨z, hz, hrel⟩, if_pos h2]
        · rw [if_neg h]; split_ifs <;> norm_num
    have h2_inc : IsIncreasing (fun ω => if G.connToSet ω a Y then (1 : ℝ) else 0) :=
      fun ω₁ ω₂ hle => by
        dsimp only
        by_cases h : G.connToSet ω₁ a Y
        · obtain ⟨z, hz, hrel⟩ := h
          have h2 : G.connToSet ω₂ a Y := ⟨z, hz, hconn_mono hle hrel⟩
          rw [if_pos ⟨z, hz, hrel⟩, if_pos h2]
        · rw [if_neg h]; split_ifs <;> norm_num
    have hcov := G.fk_fkg freePartition hp0 hp1 hq h1_inc h2_inc
    have hsub : G.fkExpect freePartition p q (fun ω =>
        (if G.connToSet ω a {x} then (1 : ℝ) else 0) * (if G.connToSet ω a Y then 1 else 0)) ≤
        G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Y) := by
      unfold fkExpect fkEventProb
      refine Finset.sum_le_sum fun ω _ => ?_
      have hnn := G.fkProb_nonneg freePartition hp0 hp1 hq0 ω
      by_cases h1 : G.connToSet ω a {x} <;> by_cases h2 : G.connToSet ω a Y
      · have h1' := h1; have h2' := h2
        obtain ⟨z1, hz1, hr1⟩ := h1; simp only [Finset.mem_singleton] at hz1; rw [hz1] at hr1
        obtain ⟨z2, hz2, hr2⟩ := h2
        have hxy : G.connToSet ω x Y := ⟨z2, hz2, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hr1) hr2⟩
        dsimp only
        rw [if_pos h1', if_pos h2', if_pos hxy]
        linarith
      · simp [h1, h2]; split_ifs <;> linarith
      · simp [h1, h2]; split_ifs <;> linarith
      · simp [h1, h2]; split_ifs <;> linarith
    have hE1 : G.fkExpect freePartition p q (fun ω => if G.connToSet ω a {x} then 1 else 0) =
        G.fkEventProb freePartition p q (fun ω => G.connToSet ω a {x}) := by
      unfold fkExpect fkEventProb; exact Finset.sum_congr rfl fun ω _ => by
        by_cases h : G.connToSet ω a {x} <;> simp [h]
    have hE2 : G.fkExpect freePartition p q (fun ω => if G.connToSet ω a Y then 1 else 0) =
        G.fkEventProb freePartition p q (fun ω => G.connToSet ω a Y) := by
      unfold fkExpect fkEventProb; exact Finset.sum_congr rfl fun ω _ => by
        by_cases h : G.connToSet ω a Y <;> simp [h]
    have hprod : G.fkEventProb freePartition p q (fun ω => G.connToSet ω a {x}) *
        G.fkEventProb freePartition p q (fun ω => G.connToSet ω a Y) ≤
        G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Y) := by
      unfold fkCov at hcov; rw [hE1, hE2] at hcov; linarith [hcov, hsub]
    have hP2_nn : 0 ≤ G.fkEventProb freePartition p q (fun ω => G.connToSet ω a Y) :=
      Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact G.fkProb_nonneg freePartition hp0 hp1 hq0 ω; exact le_rfl]
    rw [le_div_iff₀ (mul_pos hc hu)]
    nlinarith [hlink a ha, hprod, hP2_nn]
  -- Markov's inequality on `∑_{a ∈ T} 1_{a ↔ Y}`.
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hsum_exp : G.fkExpect freePartition p q (fun ω => ((T.filter (fun a => G.connToSet ω a Y)).card : ℝ)) =
      ∑ a ∈ T, G.fkEventProb freePartition p q (fun ω => G.connToSet ω a Y) := by
    unfold fkExpect fkEventProb
    calc ∑ ω, G.fkProb freePartition p q ω * ((T.filter (fun a => G.connToSet ω a Y)).card : ℝ)
        = ∑ ω, ∑ a ∈ T, if G.connToSet ω a Y then G.fkProb freePartition p q ω else 0 := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [show ((T.filter (fun a => G.connToSet ω a Y)).card : ℝ) =
              ∑ a ∈ T, if G.connToSet ω a Y then (1 : ℝ) else 0 by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]]
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ = ∑ a ∈ T, ∑ ω, if G.connToSet ω a Y then G.fkProb freePartition p q ω else 0 :=
          Finset.sum_comm
  have hmk : (u / 4 * (T.card : ℝ)) *
      G.fkEventProb freePartition p q
        (fun ω => u / 4 * (T.card : ℝ) ≤ ((T.filter (fun a => G.connToSet ω a Y)).card : ℝ)) ≤
      G.fkExpect freePartition p q (fun ω => ((T.filter (fun a => G.connToSet ω a Y)).card : ℝ)) := by
    unfold fkEventProb fkExpect
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hnn := G.fkProb_nonneg freePartition hp0 hp1 hq0 ω
    by_cases h : u / 4 * (T.card : ℝ) ≤ ((T.filter (fun a => G.connToSet ω a Y)).card : ℝ)
    · rw [if_pos h, mul_comm]; exact mul_le_mul_of_nonneg_left h hnn
    · rw [if_neg h, mul_zero]; exact mul_nonneg hnn (Nat.cast_nonneg _)
  have hsum_le : ∑ a ∈ T, G.fkEventProb freePartition p q (fun ω => G.connToSet ω a Y) ≤
      (T.card : ℝ) * (4 * G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Y) / (c * u)) := by
    calc _ ≤ ∑ _a ∈ T, (4 * G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Y) / (c * u)) :=
          Finset.sum_le_sum fun a ha => hpt a ha
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcomb : (u / 4 * (T.card : ℝ)) *
      G.fkEventProb freePartition p q
        (fun ω => u / 4 * (T.card : ℝ) ≤ ((T.filter (fun a => G.connToSet ω a Y)).card : ℝ)) ≤
      (T.card : ℝ) * (4 * G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Y) / (c * u)) :=
    hmk.trans (hsum_exp.symm ▸ hsum_le)
  have hdiv : u / 4 * G.fkEventProb freePartition p q
      (fun ω => u / 4 * (T.card : ℝ) ≤ ((T.filter (fun a => G.connToSet ω a Y)).card : ℝ)) ≤
      4 * G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Y) / (c * u) :=
    le_of_mul_le_mul_right (by linarith [hcomb]) hT_pos
  have hcu2_pos : 0 < c * u ^ 2 := by positivity
  rw [le_div_iff₀ hcu2_pos]
  have hcu_pos : 0 < c * u := mul_pos hc hu
  have hmul := (le_div_iff₀ hcu_pos).mp hdiv
  nlinarith [hmul]

/-! ### Annular binary-tree recursion (§5.2, `\eqref{rec}`) -/

/-- Exact geometric bound for the §5.2 binary-tree recursion:
if `Z 0 ≤ M₀` and `Z (j + 1) ≤ (4 / D) * (1 + Z j) + err` for all `j < k`, with `D > 4`,
then `Z k ≤ (4 / D)^k * M₀ + 4 / (D - 4) + (D / (D - 4)) * err`. -/
theorem annular_tree_recursion (Z : ℕ → ℝ) {D M₀ err : ℝ}
    (hD : 4 < D) (hM₀ : 0 ≤ M₀) (herr : 0 ≤ err)
    (k : ℕ) (h0 : Z 0 ≤ M₀)
    (hrec : ∀ j < k, Z (j + 1) ≤ (4 / D) * (1 + Z j) + err) :
    Z k ≤ (4 / D) ^ k * M₀ + 4 / (D - 4) + (D / (D - 4)) * err := by
  have hD_pos : 0 < D := by linarith
  have hDm4_pos : 0 < D - 4 := by linarith
  set r : ℝ := 4 / D
  have hr_pos : 0 < r := div_pos (by norm_num) hD_pos
  have hr_lt1 : r < 1 := (div_lt_one hD_pos).mpr hD
  have hfixed : r * (1 + (4 / (D - 4) + (D / (D - 4)) * err)) + err =
      4 / (D - 4) + (D / (D - 4)) * err := by
    dsimp only [r]; field_simp [hD_pos.ne', hDm4_pos.ne']; ring
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    have h1 : 0 ≤ 4 / (D - 4) := div_nonneg (by norm_num) hDm4_pos.le
    have h2 : 0 ≤ (D / (D - 4)) * err := mul_nonneg (div_nonneg hD_pos.le hDm4_pos.le) herr
    linarith
  | succ k ih =>
    have ihk := ih fun j hj => hrec j (Nat.lt_succ_of_lt hj)
    have hstep := hrec k (Nat.lt_succ_self k)
    calc Z (k + 1) ≤ r * (1 + Z k) + err := hstep
      _ ≤ r * (1 + (r ^ k * M₀ + 4 / (D - 4) + (D / (D - 4)) * err)) + err := by
          nlinarith [ihk, hr_pos]
      _ = r ^ (k + 1) * M₀ + (r * (1 + (4 / (D - 4) + (D / (D - 4)) * err)) + err) := by ring
      _ = r ^ (k + 1) * M₀ + 4 / (D - 4) + (D / (D - 4)) * err := by rw [hfixed]; ring

end FkSlab.FinGraph
