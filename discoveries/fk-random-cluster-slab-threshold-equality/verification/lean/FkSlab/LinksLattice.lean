import FkSlab.PowerLaw

/-!
# §3 Deficits and Links in Free Boxes, and §4 Two Compatible Scales

This module formalizes §3 (Lemma `links`) and §4 (two compatible scales, dichotomy) of
`notes/proof.tex` on the integer lattice `ℤ^d` (`d ≥ 3`, `q ≥ 1`).

Contents:
1. General Holley monotone coupling (`holley_monotone_coupling`) for probability measures on
   `Config E` satisfying the Holley lattice condition, and its specialization to a finite FK
   measure conditioned on a decreasing event (`exists_param_cond_dec_coupling`).
2. Finite-volume density deficit threshold `rScale` (`\eqref{density}`) and coverage transfer.
3. Deficits: Cauchy–Schwarz lower bound on nonboundary pair sums and axial step extraction
   (`\eqref{step}`), using `Links.deficit_cs_expect` and `LocalConn.free_axial_double_step`.
4. Amplification (§3 *Amplification*): Markov good-parameter set (`\eqref{influence}`),
   prefix covariance bounds via `eventU`, `Local.fk_level_set_ineq`, and
   `Links.amplification_iter`.
5. Joins (§3 *Joins*): deterministic station sequence, union bound using `TorusLocal` and
   `PowerLaw.fk_power_law_h`, proving `lemma_links`.
6. §4 Two compatible scales: `exists_good_r_ratio` and Case 1 (`case1_seed`).
-/

namespace FkSlab

open FinGraph MeasureTheory

/-! ### 1. General Holley monotone coupling and conditioned-decreasing coupling -/

section HolleyCoupling

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A probability measure `μ` dominates `ν` under Holley's lattice condition if
`μ ω₁ * ν ω₂ ≤ ν (cfgMax ω₁ ω₂) * μ (cfgMin ω₁ ω₂)` for all `ω₁, ω₂ : Config E`. -/
def HolleyCond (μ ν : Config E → ℝ) : Prop :=
  ∀ ω₁ ω₂ : Config E, μ ω₁ * ν ω₂ ≤ ν (cfgMax ω₁ ω₂) * μ (cfgMin ω₁ ω₂)

/-- Conditioning `μ` and `ν` on a single coordinate `e = b` preserves `HolleyCond`,
and `HolleyCond` also gives `μ(ω_e = 1) ≤ ν(ω_e = 1)`. -/
private lemma holley_marginal_le {μ ν : Config E → ℝ}
    (hμ_nn : ∀ ω, 0 ≤ μ ω) (hν_nn : ∀ ω, 0 ≤ ν ω)
    (hμ_sum : ∑ ω, μ ω = 1) (hν_sum : ∑ ω, ν ω = 1)
    (hcond : HolleyCond μ ν) (e : E) :
    (∑ ω, if ω e = true then μ ω else 0) ≤ (∑ ω, if ω e = true then ν ω else 0) := by
  have h := holley_inequality_two hμ_nn hν_nn hμ_sum hν_sum hcond
    (f := fun ω => if ω e = true then (1 : ℝ) else 0)
    (g := fun ω => if ω e = true then (1 : ℝ) else 0)
    (fun ω₁ ω₂ hle => by
      by_cases h1 : ω₁ e = true
      · rw [if_pos h1, if_pos (hle e h1)]
      · rw [if_neg h1]; split_ifs <;> norm_num)
  simpa only [mul_ite, mul_one, mul_zero] using h

/-- **General Holley monotone coupling** on any finite Boolean cube `Config E`:
if `μ, ν` are probability measures on `Config E` satisfying
`μ ω₁ * ν ω₂ ≤ ν (cfgMax ω₁ ω₂) * μ (cfgMin ω₁ ω₂)`, then there exists a coupling
`π : Config E × Config E → ℝ` supported on `{ω₁ ≤ ω₂}` with marginals `μ` and `ν`. -/
theorem holley_monotone_coupling {μ ν : Config E → ℝ}
    (hμ_nn : ∀ ω, 0 ≤ μ ω) (hν_nn : ∀ ω, 0 ≤ ν ω)
    (hμ_sum : ∑ ω, μ ω = 1) (hν_sum : ∑ ω, ν ω = 1)
    (hcond : HolleyCond μ ν) :
    ∃ π : Config E × Config E → ℝ,
      (∀ pr, 0 ≤ π pr) ∧
      (∑ pr, π pr = 1) ∧
      (∀ ω₁ ω₂, 0 < π (ω₁, ω₂) → ω₁ ≤ ω₂) ∧
      (∀ ω₁, ∑ ω₂, π (ω₁, ω₂) = μ ω₁) ∧
      (∀ ω₂, ∑ ω₁, π (ω₁, ω₂) = ν ω₂) := by
  classical
  -- Induction on `n = |E|` via `Equiv (Fin n) E`.
  suffices hfin : ∀ (n : ℕ) (μ ν : Config (Fin n) → ℝ),
      (∀ ω, 0 ≤ μ ω) → (∀ ω, 0 ≤ ν ω) →
      (∑ ω, μ ω = 1) → (∑ ω, ν ω = 1) →
      HolleyCond μ ν →
      ∃ π : Config (Fin n) × Config (Fin n) → ℝ,
        (∀ pr, 0 ≤ π pr) ∧ (∑ pr, π pr = 1) ∧
        (∀ ω₁ ω₂, 0 < π (ω₁, ω₂) → ω₁ ≤ ω₂) ∧
        (∀ ω₁, ∑ ω₂, π (ω₁, ω₂) = μ ω₁) ∧
        (∀ ω₂, ∑ ω₁, π (ω₁, ω₂) = ν ω₂) by
    let eqv := (Fintype.equivFin E).symm
    let toF : Config E → Config (Fin (Fintype.card E)) := fun ω i => ω (eqv i)
    let frF : Config (Fin (Fintype.card E)) → Config E := fun ω e => ω (eqv.symm e)
    have htf : Function.LeftInverse frF toF := fun ω => by funext e; simp [frF, toF]
    have hft : Function.RightInverse frF toF := fun ω => by funext i; simp [frF, toF]
    let eCfg : Config E ≃ Config (Fin (Fintype.card E)) := ⟨toF, frF, htf, hft⟩
    have hmax : ∀ ω₁ ω₂, frF (cfgMax ω₁ ω₂) = cfgMax (frF ω₁) (frF ω₂) := fun _ _ => rfl
    have hmin : ∀ ω₁ ω₂, frF (cfgMin ω₁ ω₂) = cfgMin (frF ω₁) (frF ω₂) := fun _ _ => rfl
    obtain ⟨π', hnn, hsum, hsupp, hm1, hm2⟩ := hfin (Fintype.card E) (μ ∘ frF) (ν ∘ frF)
      (fun _ => hμ_nn _) (fun _ => hν_nn _)
      ((Fintype.sum_equiv eCfg.symm (μ ∘ frF) μ fun _ => rfl).trans hμ_sum)
      ((Fintype.sum_equiv eCfg.symm (ν ∘ frF) ν fun _ => rfl).trans hν_sum)
      (fun ω₁ ω₂ => by dsimp only [Function.comp]; rw [hmax, hmin]; exact hcond _ _)
    refine ⟨fun pr => π' (toF pr.1, toF pr.2), fun _ => hnn _, ?_, ?_, ?_, ?_⟩
    · exact (Fintype.sum_equiv (Equiv.prodCongr eCfg eCfg) (fun pr => π' (toF pr.1, toF pr.2)) π' fun _ => rfl).trans hsum
    · intro ω₁ ω₂ hp e; exact hsupp _ _ hp (eqv.symm e) |> fun h => by simpa [toF] using h
    · intro ω₁; calc ∑ ω₂, π' (toF ω₁, toF ω₂)
          = ∑ ω₂', π' (toF ω₁, ω₂') := Fintype.sum_equiv eCfg _ _ fun _ => rfl
        _ = μ (frF (toF ω₁)) := hm1 (toF ω₁)
        _ = μ ω₁ := by rw [htf]
    · intro ω₂; calc ∑ ω₁, π' (toF ω₁, toF ω₂)
          = ∑ ω₁', π' (ω₁', toF ω₂) := Fintype.sum_equiv eCfg _ _ fun _ => rfl
        _ = ν (frF (toF ω₂)) := hm2 (toF ω₂)
        _ = ν ω₂ := by rw [htf]
  intro n; induction n with
  | zero =>
    intro μ ν hμ_nn hν_nn hμ_sum hν_sum _
    refine ⟨fun pr => μ pr.1 * ν pr.2, fun pr => mul_nonneg (hμ_nn _) (hν_nn _), ?_, ?_, ?_, ?_⟩
    · rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hν_sum, mul_one, hμ_sum]
    · intro ω₁ ω₂ _ i; exact Fin.elim0 i
    · intro ω₁; simp_rw [← Finset.mul_sum, hν_sum, mul_one]
    · intro ω₂; simp_rw [← Finset.sum_mul, hμ_sum, one_mul]
  | succ n ih =>
    intro μ ν hμ_nn hν_nn hμ_sum hν_sum hcond
    let snoc (ω : Config (Fin n)) (b : Bool) : Config (Fin (n + 1)) := Fin.snoc ω b
    let init (ω : Config (Fin (n + 1))) : Config (Fin n) := fun i => ω i.castSucc
    let last (ω : Config (Fin (n + 1))) : Bool := ω (Fin.last n)
    have hsnoc_split : ∀ (f : Config (Fin (n + 1)) → ℝ),
        ∑ ω, f ω = (∑ τ, f (snoc τ false)) + (∑ τ, f (snoc τ true)) := by
      intro f
      let e : Config (Fin n) × Bool ≃ Config (Fin (n + 1)) :=
        ⟨fun pr => snoc pr.1 pr.2, fun ω => (init ω, last ω),
         fun pr => Prod.ext (by funext i; simp [init, snoc, Fin.snoc_castSucc]) (by simp [last, snoc, Fin.snoc_last]),
         fun ω => by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snoc, init, last, Fin.snoc_last, Fin.snoc_castSucc]⟩
      rw [← Fintype.sum_equiv e (fun pr => f (snoc pr.1 pr.2)) f (fun _ => rfl),
          Fintype.sum_prod_type_right, Fintype.sum_bool, add_comm]
    let pμ : ℝ := ∑ τ, μ (snoc τ true)
    let pν : ℝ := ∑ τ, ν (snoc τ true)
    have hpμ0 : 0 ≤ pμ := Finset.sum_nonneg fun _ _ => hμ_nn _
    have hpν0 : 0 ≤ pν := Finset.sum_nonneg fun _ _ => hν_nn _
    have hpμ_c : 1 - pμ = ∑ τ, μ (snoc τ false) := by linarith [hsnoc_split μ, hμ_sum]
    have hpν_c : 1 - pν = ∑ τ, ν (snoc τ false) := by linarith [hsnoc_split ν, hν_sum]
    have hpμ1 : pμ ≤ 1 := by linarith [Finset.sum_nonneg (s := Finset.univ) fun τ _ => hμ_nn (snoc τ false)]
    have hpν1 : pν ≤ 1 := by linarith [Finset.sum_nonneg (s := Finset.univ) fun τ _ => hν_nn (snoc τ false)]
    have hple : pμ ≤ pν := by
      have h := holley_marginal_le hμ_nn hν_nn hμ_sum hν_sum hcond (Fin.last n)
      have hm : ∀ (f : Config (Fin (n + 1)) → ℝ),
          (∑ ω, if ω (Fin.last n) = true then f ω else 0) = ∑ τ, f (snoc τ true) := fun f => by
        rw [hsnoc_split]; simp [snoc, Fin.snoc_last]
      rw [hm μ, hm ν] at h; exact h
    -- Helper: conditional measures for `(b₁, b₂)` with `b₁ ≤ b₂` satisfy `HolleyCond`.
    have hcond_sub : ∀ (b₁ b₂ : Bool), (b₁ = true → b₂ = true) →
        let m₁ := ∑ τ, μ (snoc τ b₁)
        let m₂ := ∑ τ, ν (snoc τ b₂)
        0 < m₁ → 0 < m₂ →
        HolleyCond (fun τ => μ (snoc τ b₁) / m₁) (fun τ => ν (snoc τ b₂) / m₂) := by
      intro b₁ b₂ hle m₁ m₂ hm₁ hm₂ τ₁ τ₂
      have hmax_s : cfgMax (snoc τ₁ b₁) (snoc τ₂ b₂) = snoc (cfgMax τ₁ τ₂) b₂ := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [cfgMax, snoc, Fin.snoc_last]; cases b₁ <;> cases b₂ <;> simp_all
        · simp only [cfgMax, snoc, Fin.snoc_castSucc]
      have hmin_s : cfgMin (snoc τ₁ b₁) (snoc τ₂ b₂) = snoc (cfgMin τ₁ τ₂) b₁ := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [cfgMin, snoc, Fin.snoc_last]; cases b₁ <;> cases b₂ <;> simp_all
        · simp only [cfgMin, snoc, Fin.snoc_castSucc]
      have hc := hcond (snoc τ₁ b₁) (snoc τ₂ b₂)
      rw [hmax_s, hmin_s] at hc
      have hden : 0 < m₁ * m₂ := mul_pos hm₁ hm₂
      calc (μ (snoc τ₁ b₁) / m₁) * (ν (snoc τ₂ b₂) / m₂)
          = (μ (snoc τ₁ b₁) * ν (snoc τ₂ b₂)) / (m₁ * m₂) := by ring
        _ ≤ (ν (snoc (cfgMax τ₁ τ₂) b₂) * μ (snoc (cfgMin τ₁ τ₂) b₁)) / (m₁ * m₂) :=
            div_le_div_of_nonneg_right hc hden.le
        _ = (ν (snoc (cfgMax τ₁ τ₂) b₂) / m₂) * (μ (snoc (cfgMin τ₁ τ₂) b₁) / m₁) := by ring
    -- Build the 3 branch couplings with weights `w00 = 1 - pν`, `w01 = pν - pμ`, `w11 = pμ`.
    let w00 := 1 - pν
    let w01 := pν - pμ
    let w11 := pμ
    have hw00 : 0 ≤ w00 := by linarith
    have hw01 : 0 ≤ w01 := by linarith
    have hw11 : 0 ≤ w11 := hpμ0
    have hbranch : ∀ (b₁ b₂ : Bool), (b₁ = true → b₂ = true) →
        ∀ (w : ℝ), 0 ≤ w → (0 < w → 0 < ∑ τ, μ (snoc τ b₁) ∧ 0 < ∑ τ, ν (snoc τ b₂)) →
        ∃ πb : Config (Fin n) × Config (Fin n) → ℝ,
          (∀ pr, 0 ≤ πb pr) ∧
          (∀ τ₁ τ₂, 0 < πb (τ₁, τ₂) → τ₁ ≤ τ₂) ∧
          (∀ τ₁, ∑ τ₂, πb (τ₁, τ₂) = if ∑ τ, μ (snoc τ b₁) = 0 then 0 else w * (μ (snoc τ₁ b₁) / ∑ τ, μ (snoc τ b₁))) ∧
          (∀ τ₂, ∑ τ₁, πb (τ₁, τ₂) = if ∑ τ, ν (snoc τ b₂) = 0 then 0 else w * (ν (snoc τ₂ b₂) / ∑ τ, ν (snoc τ b₂))) := by
      intro b₁ b₂ hle w hw hpos
      by_cases hw0 : w = 0
      · subst hw0
        exact ⟨fun _ => 0, fun _ => le_rfl, fun _ _ h => (lt_irrefl 0 h).elim,
          fun _ => by simp, fun _ => by simp⟩
      · have hw_pos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
        obtain ⟨hm₁, hm₂⟩ := hpos hw_pos
        obtain ⟨π', hnn, _, hsupp, hm1, hm2⟩ := ih
          (fun τ => μ (snoc τ b₁) / ∑ τ', μ (snoc τ' b₁))
          (fun τ => ν (snoc τ b₂) / ∑ τ', ν (snoc τ' b₂))
          (fun _ => div_nonneg (hμ_nn _) hm₁.le) (fun _ => div_nonneg (hν_nn _) hm₂.le)
          (by rw [← Finset.sum_div, div_self hm₁.ne']) (by rw [← Finset.sum_div, div_self hm₂.ne'])
          (hcond_sub b₁ b₂ hle hm₁ hm₂)
        refine ⟨fun pr => w * π' pr, fun _ => mul_nonneg hw (hnn _),
          fun τ₁ τ₂ h => hsupp τ₁ τ₂ (pos_of_mul_pos_right h hw),
          fun τ₁ => by rw [if_neg hm₁.ne', ← Finset.mul_sum, hm1],
          fun τ₂ => by rw [if_neg hm₂.ne', ← Finset.mul_sum, hm2]⟩
    obtain ⟨π00, h00_nn, h00_s, h00_1, h00_2⟩ := hbranch false false (by simp) w00 hw00 fun hw =>
      ⟨by rw [← hpμ_c]; linarith, by rw [← hpν_c]; linarith⟩
    obtain ⟨π01, h01_nn, h01_s, h01_1, h01_2⟩ := hbranch false true (by simp) w01 hw01 fun hw =>
      ⟨by rw [← hpμ_c]; linarith, by linarith⟩
    obtain ⟨π11, h11_nn, h11_s, h11_1, h11_2⟩ := hbranch true true (fun h => h) w11 hw11 fun hw =>
      ⟨hw, by linarith⟩
    let π (pr : Config (Fin (n + 1)) × Config (Fin (n + 1))) : ℝ :=
      match last pr.1, last pr.2 with
      | false, false => π00 (init pr.1, init pr.2)
      | false, true  => π01 (init pr.1, init pr.2)
      | true,  true  => π11 (init pr.1, init pr.2)
      | true,  false => 0
    have hinit_snoc : ∀ τ b, init (snoc τ b) = τ := fun τ b => by funext i; simp [init, snoc, Fin.snoc_castSucc]
    have hlast_snoc : ∀ τ b, last (snoc τ b) = b := fun τ b => by simp [last, snoc, Fin.snoc_last]
    have hzero_μ : ∀ τ b, (∑ τ', μ (snoc τ' b)) = 0 → μ (snoc τ b) = 0 := fun τ b hs =>
      le_antisymm (by rw [← hs]; exact Finset.single_le_sum (fun _ _ => hμ_nn _) (Finset.mem_univ τ)) (hμ_nn _)
    have hzero_ν : ∀ τ b, (∑ τ', ν (snoc τ' b)) = 0 → ν (snoc τ b) = 0 := fun τ b hs =>
      le_antisymm (by rw [← hs]; exact Finset.single_le_sum (fun _ _ => hν_nn _) (Finset.mem_univ τ)) (hν_nn _)
    have hm1_π : ∀ ω₁, ∑ ω₂, π (ω₁, ω₂) = μ ω₁ := by
      intro ω₁
      have hω : ω₁ = snoc (init ω₁) (last ω₁) := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snoc, init, last, Fin.snoc_last, Fin.snoc_castSucc]
      rw [hsnoc_split]; cases hb : last ω₁
      · have h0 : ∑ τ₂, π (ω₁, snoc τ₂ false) = ∑ τ₂, π00 (init ω₁, τ₂) :=
          Finset.sum_congr rfl fun τ₂ _ => by dsimp only [π]; rw [hb, hlast_snoc, hinit_snoc]
        have h1 : ∑ τ₂, π (ω₁, snoc τ₂ true) = ∑ τ₂, π01 (init ω₁, τ₂) :=
          Finset.sum_congr rfl fun τ₂ _ => by dsimp only [π]; rw [hb, hlast_snoc, hinit_snoc]
        rw [h0, h1, h00_1, h01_1, hω, hb]
        by_cases hz : ∑ τ, μ (snoc τ false) = 0
        · simp [hz, hzero_μ (init ω₁) false hz]
        · rw [if_neg hz, if_neg hz, ← hpμ_c]
          have hne : 1 - pμ ≠ 0 := by rwa [hpμ_c]
          have hinit_eq : init (snoc (init ω₁) false) = init ω₁ := hinit_snoc _ _
          rw [hinit_eq]; dsimp only [w00, w01]; field_simp; ring
      · have h0 : ∑ τ₂, π (ω₁, snoc τ₂ false) = 0 :=
          Finset.sum_eq_zero fun τ₂ _ => by dsimp only [π]; rw [hb, hlast_snoc]
        have h1 : ∑ τ₂, π (ω₁, snoc τ₂ true) = ∑ τ₂, π11 (init ω₁, τ₂) :=
          Finset.sum_congr rfl fun τ₂ _ => by dsimp only [π]; rw [hb, hlast_snoc, hinit_snoc]
        rw [h0, zero_add, h1, h11_1, hω, hb]
        by_cases hz : ∑ τ, μ (snoc τ true) = 0
        · simp [hz, hzero_μ (init ω₁) true hz]
        · rw [if_neg hz]
          have hinit_eq : init (snoc (init ω₁) true) = init ω₁ := hinit_snoc _ _
          rw [hinit_eq]; dsimp only [w11, pμ] at *; field_simp
    have hm2_π : ∀ ω₂, ∑ ω₁, π (ω₁, ω₂) = ν ω₂ := by
      intro ω₂
      have hω : ω₂ = snoc (init ω₂) (last ω₂) := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snoc, init, last, Fin.snoc_last, Fin.snoc_castSucc]
      rw [hsnoc_split]; cases hb : last ω₂
      · have h0 : ∑ τ₁, π (snoc τ₁ false, ω₂) = ∑ τ₁, π00 (τ₁, init ω₂) :=
          Finset.sum_congr rfl fun τ₁ _ => by dsimp only [π]; rw [hb, hlast_snoc, hinit_snoc]
        have h1 : ∑ τ₁, π (snoc τ₁ true, ω₂) = 0 :=
          Finset.sum_eq_zero fun τ₁ _ => by dsimp only [π]; rw [hb, hlast_snoc]
        rw [h0, h1, add_zero, h00_2, hω, hb]
        by_cases hz : ∑ τ, ν (snoc τ false) = 0
        · simp [hz, hzero_ν (init ω₂) false hz]
        · rw [if_neg hz, ← hpν_c]
          have hne : 1 - pν ≠ 0 := by rwa [hpν_c]
          have hinit_eq : init (snoc (init ω₂) false) = init ω₂ := hinit_snoc _ _
          rw [hinit_eq]; dsimp only [w00]; field_simp
      · have h0 : ∑ τ₁, π (snoc τ₁ false, ω₂) = ∑ τ₁, π01 (τ₁, init ω₂) :=
          Finset.sum_congr rfl fun τ₁ _ => by dsimp only [π]; rw [hb, hlast_snoc, hinit_snoc]
        have h1 : ∑ τ₁, π (snoc τ₁ true, ω₂) = ∑ τ₁, π11 (τ₁, init ω₂) :=
          Finset.sum_congr rfl fun τ₁ _ => by dsimp only [π]; rw [hb, hlast_snoc, hinit_snoc]
        rw [h0, h1, h01_2, h11_2, hω, hb]
        by_cases hz : ∑ τ, ν (snoc τ true) = 0
        · simp [hz, hzero_ν (init ω₂) true hz]
        · rw [if_neg hz, if_neg hz]
          have hinit_eq : init (snoc (init ω₂) true) = init ω₂ := hinit_snoc _ _
          rw [hinit_eq]; dsimp only [w01, w11, pν] at *; field_simp; ring
    refine ⟨π, ?_, ?_, ?_, hm1_π, hm2_π⟩
    · intro pr; dsimp only [π]; cases last pr.1 <;> cases last pr.2
      · exact h00_nn _
      · exact h01_nn _
      · exact le_rfl
      · exact h11_nn _
    · rw [Fintype.sum_prod_type]; simp_rw [hm1_π, hμ_sum]
    · intro ω₁ ω₂ hpos i; dsimp only [π] at hpos
      refine Fin.lastCases ?_ (fun j => ?_) i
      · cases h1 : last ω₁ <;> cases h2 : last ω₂
        · intro h; simp [last] at h1; rw [h1] at h; exact absurd h Bool.false_ne_true
        · intro _; exact h2
        · rw [h1, h2] at hpos; exact absurd hpos (lt_irrefl 0)
        · intro _; exact h2
      · cases h1 : last ω₁ <;> cases h2 : last ω₂
        · rw [h1, h2] at hpos; exact h00_s _ _ hpos j
        · rw [h1, h2] at hpos; exact h01_s _ _ hpos j
        · rw [h1, h2] at hpos; exact absurd hpos (lt_irrefl 0)
        · rw [h1, h2] at hpos; exact h11_s _ _ hpos j

/-- Derivative of `fkEventProb` for any event `B` in a finite FK measure. -/
lemma hasDerivAt_fkEventProb {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) {q : ℝ} (hq : 0 < q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (B : Config E → Prop) [DecidablePred B] :
    HasDerivAt (fun t => G.fkEventProb ξ t q B)
      (G.fkCov ξ p q (fun ω => if B ω then 1 else 0) (fun ω => (openCount ω : ℝ)) /
        (p * (1 - p))) p := by
  have hd := G.hasDerivAt_fkExpect ξ hq (fun ω => if B ω then (1 : ℝ) else 0) hp0 hp1
  have hsum_cov : (∑ e : E, G.fkCov ξ p q (fun ω => if B ω then (1 : ℝ) else 0)
        (fun ω => if ω e = true then (1 : ℝ) else 0)) =
      G.fkCov ξ p q (fun ω => if B ω then (1 : ℝ) else 0) (fun ω => (openCount ω : ℝ)) := by
    unfold fkCov fkExpect
    have hopen : ∀ ω : Config E, (openCount ω : ℝ) = ∑ e : E, if ω e = true then (1 : ℝ) else 0 := fun ω => by
      unfold openCount; rw [Finset.sum_boole]
    have hterm1 : (∑ ω, G.fkProb ξ p q ω * ((if B ω then (1 : ℝ) else 0) * (openCount ω : ℝ))) =
        ∑ e : E, ∑ ω, G.fkProb ξ p q ω * ((if B ω then (1 : ℝ) else 0) * if ω e = true then (1 : ℝ) else 0) := by
      simp_rw [hopen, Finset.mul_sum]; exact Finset.sum_comm
    have hterm2 : (∑ ω, G.fkProb ξ p q ω * (openCount ω : ℝ)) =
        ∑ e : E, ∑ ω, G.fkProb ξ p q ω * if ω e = true then (1 : ℝ) else 0 := by
      simp_rw [hopen, Finset.mul_sum]; exact Finset.sum_comm
    rw [hterm1, hterm2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have heq : (fun t => G.fkEventProb ξ t q B) =
      (fun t => G.fkExpect ξ t q (fun ω => if B ω then (1 : ℝ) else 0)) := by
    funext t; unfold fkEventProb fkExpect
    exact Finset.sum_congr rfl fun ω _ => by by_cases h : B ω <;> simp [h]
  rw [heq]; exact hd.congr_deriv (by rw [hsum_cov])

/-- Integrated open-edge deficit under conditioning on a decreasing event `B`:
`∫ t in a..b, (E_t[#open] - E_t[#open | B]) ≤ (1/4) * log (1 / P_b(B))`. -/
theorem fk_cond_dec_integrated_diff {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) {q a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1) (hq : 1 ≤ q)
    (B : Config E → Prop) [DecidablePred B]
    (hB_dec : ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → B ω₂ → B ω₁)
    (hB_pos_b : 0 < G.fkEventProb ξ b q B) :
    (∫ t in a..b,
      (G.fkExpect ξ t q (fun ω => (openCount ω : ℝ)) -
       (∑ ω, if B ω then G.fkProb ξ t q ω * (openCount ω : ℝ) else 0) / G.fkEventProb ξ t q B)) ≤
    (1 / 4 : ℝ) * Real.log (1 / G.fkEventProb ξ b q B) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- `P_t(B)` is antitone in `t`, hence `≥ P_b(B) > 0` on `[a, b]`.
  have hB_ge : ∀ t ∈ Set.Icc a b, G.fkEventProb ξ b q B ≤ G.fkEventProb ξ t q B := by
    intro t ht
    have hcomp := G.fkEventProb_mono_param (ξ₁ := ξ) (ξ₂ := ξ) le_rfl
      (ha0.le.trans ht.1) ht.2 hb1.le hq
      (A := fun ω => ¬ B ω) (fun ω₁ ω₂ hle h1 h2 => h1 (hB_dec ω₁ ω₂ hle h2))
    have hc1 := G.fkEventProb_compl ξ (ha0.le.trans ht.1) (ht.2.trans hb1.le) hq0 B
    have hc2 := G.fkEventProb_compl ξ (ha0.le.trans hab) hb1.le hq0 B
    linarith
  have hB_pos : ∀ t ∈ Set.Icc a b, 0 < G.fkEventProb ξ t q B :=
    fun t ht => lt_of_lt_of_le hB_pos_b (hB_ge t ht)
  let diff (t : ℝ) : ℝ :=
    G.fkExpect ξ t q (fun ω => (openCount ω : ℝ)) -
      (∑ ω, if B ω then G.fkProb ξ t q ω * (openCount ω : ℝ) else 0) / G.fkEventProb ξ t q B
  have hdiff_nn : ∀ t ∈ Set.Icc a b, 0 ≤ diff t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
    have hhol := fk_holley_cond_dec G ξ ht0 ht1 hq B hB_dec (hB_pos t ht)
      (f := fun ω => (openCount ω : ℝ)) (g := fun ω => (openCount ω : ℝ))
      (fun ω₁ ω₂ hle => by exact_mod_cast openCount_le_of_le hle)
    dsimp only [diff]; linarith
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => -(1 / 4 : ℝ) * Real.log (G.fkEventProb ξ s q B))
        ((-1 / 4 : ℝ) * (G.fkCov ξ t q (fun ω => if B ω then 1 else 0) (fun ω => (openCount ω : ℝ)) /
          (t * (1 - t) * G.fkEventProb ξ t q B))) t := by
    intro t ht; rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
    have hd := (hasDerivAt_fkEventProb G ξ hq0 ht0 ht1 B).log (hB_pos t ht).ne'
    refine hd.const_mul (-(1 / 4 : ℝ)) |>.congr_deriv ?_; field_simp
  have hcov_eq : ∀ t ∈ Set.Icc a b,
      G.fkCov ξ t q (fun ω => if B ω then 1 else 0) (fun ω => (openCount ω : ℝ)) =
      -(G.fkEventProb ξ t q B * diff t) := by
    intro t ht
    have hne : G.fkEventProb ξ t q B ≠ 0 := (hB_pos t ht).ne'
    unfold fkCov fkExpect diff
    have h1 : (∑ ω, G.fkProb ξ t q ω * ((if B ω then (1 : ℝ) else 0) * (openCount ω : ℝ))) =
        ∑ ω, if B ω then G.fkProb ξ t q ω * (openCount ω : ℝ) else 0 :=
      Finset.sum_congr rfl fun ω _ => by by_cases h : B ω <;> simp [h]
    have h2 : (∑ ω, G.fkProb ξ t q ω * (if B ω then (1 : ℝ) else 0)) = G.fkEventProb ξ t q B := by
      unfold fkEventProb; exact Finset.sum_congr rfl fun ω _ => by by_cases h : B ω <;> simp [h]
    rw [h1, h2]; unfold fkExpect; field_simp; ring
  have hsub_Ioo : Set.uIcc a b ⊆ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hab]; exact fun t ht => ⟨lt_of_lt_of_le ha0 ht.1, lt_of_le_of_lt ht.2 hb1⟩
  have hcont_P : ContinuousOn (fun t => G.fkEventProb ξ t q B) (Set.uIcc a b) := by
    have heq : (fun t => G.fkEventProb ξ t q B) =
        (fun t => G.fkExpect ξ t q (fun ω => if B ω then (1 : ℝ) else 0)) := by
      funext t; unfold fkEventProb fkExpect
      exact Finset.sum_congr rfl fun ω _ => by by_cases h : B ω <;> simp [h]
    rw [heq]; exact (G.continuousOn_fkExpect ξ hq0 _).mono hsub_Ioo
  have hcont_num : ContinuousOn (fun t => ∑ ω, if B ω then G.fkProb ξ t q ω * (openCount ω : ℝ) else 0)
      (Set.uIcc a b) := by
    have heq : (fun t => ∑ ω, if B ω then G.fkProb ξ t q ω * (openCount ω : ℝ) else 0) =
        (fun t => G.fkExpect ξ t q (fun ω => if B ω then (openCount ω : ℝ) else 0)) := by
      funext t; unfold fkExpect; exact Finset.sum_congr rfl fun ω _ => by by_cases h : B ω <;> simp [h]
    rw [heq]; exact (G.continuousOn_fkExpect ξ hq0 _).mono hsub_Ioo
  have hcont_diff : ContinuousOn diff (Set.uIcc a b) :=
    ((G.continuousOn_fkExpect ξ hq0 _).mono hsub_Ioo).sub
      (hcont_num.div hcont_P fun t ht => by rw [Set.uIcc_of_le hab] at ht; exact (hB_pos t ht).ne')
  have hcont_rhs : ContinuousOn (fun t =>
      (-1 / 4 : ℝ) * (G.fkCov ξ t q (fun ω => if B ω then 1 else 0) (fun ω => (openCount ω : ℝ)) /
        (t * (1 - t) * G.fkEventProb ξ t q B))) (Set.uIcc a b) := by
    have heq : Set.EqOn (fun t =>
        (-1 / 4 : ℝ) * (G.fkCov ξ t q (fun ω => if B ω then 1 else 0) (fun ω => (openCount ω : ℝ)) /
          (t * (1 - t) * G.fkEventProb ξ t q B)))
        (fun t => (1 / 4 : ℝ) * (diff t / (t * (1 - t)))) (Set.uIcc a b) := by
      intro t ht; rw [Set.uIcc_of_le hab] at ht; dsimp only
      rw [hcov_eq t ht]; have hne : G.fkEventProb ξ t q B ≠ 0 := (hB_pos t ht).ne'
      field_simp
    refine ContinuousOn.congr ?_ heq
    exact continuousOn_const.mul (hcont_diff.div
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      fun t ht => by rw [Set.uIcc_of_le hab] at ht; exact mul_ne_zero (ha0.trans_le ht.1).ne' (sub_ne_zero.mpr (lt_of_le_of_lt ht.2 hb1).ne'))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_rhs.intervalIntegrable
  have hpt : ∀ t ∈ Set.Icc a b,
      diff t ≤ (-1 / 4 : ℝ) * (G.fkCov ξ t q (fun ω => if B ω then 1 else 0) (fun ω => (openCount ω : ℝ)) /
        (t * (1 - t) * G.fkEventProb ξ t q B)) := by
    intro t ht
    rw [hcov_eq t ht]
    have hne : G.fkEventProb ξ t q B ≠ 0 := (hB_pos t ht).ne'
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
    have hden_pos : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
    have hden_le : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    rw [show (-1 / 4 : ℝ) * (-(G.fkEventProb ξ t q B * diff t) / (t * (1 - t) * G.fkEventProb ξ t q B)) =
        diff t / (4 * (t * (1 - t))) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hdiff_nn t ht]
  have hint := intervalIntegral.integral_mono_on (μ := volume) hab
    hcont_diff.intervalIntegrable hcont_rhs.intervalIntegrable hpt
  rw [hftc] at hint
  have hlog_a : Real.log (G.fkEventProb ξ a q B) ≤ 0 :=
    Real.log_nonpos (hB_pos a ⟨le_rfl, hab⟩).le (G.fkEventProb_le_one ξ ha0.le (hab.trans hb1.le) hq0 B)
  have hlog_inv : -Real.log (G.fkEventProb ξ b q B) = Real.log (1 / G.fkEventProb ξ b q B) := by
    rw [one_div, Real.log_inv]
  linarith

/-- Produces `t ∈ [a, b]` and a monotone coupling `π` of `φ_t(· | B)` below `φ_t`
whose expected number of differing edges is at most `log (1 / P_b(B)) / (4 * (b - a))`. -/
theorem exists_param_cond_dec_coupling {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) {q a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (hq : 1 ≤ q)
    (B : Config E → Prop) [DecidablePred B]
    (hB_dec : ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → B ω₂ → B ω₁)
    (hB_pos_b : 0 < G.fkEventProb ξ b q B) :
    ∃ (t : ℝ) (π : Config E × Config E → ℝ),
      t ∈ Set.Icc a b ∧
      0 < G.fkEventProb ξ t q B ∧
      (∀ pr, 0 ≤ π pr) ∧
      (∑ pr, π pr = 1) ∧
      (∀ ω₁ ω₂, 0 < π (ω₁, ω₂) → ω₁ ≤ ω₂) ∧
      (∀ ω₁, ∑ ω₂, π (ω₁, ω₂) = if B ω₁ then G.fkProb ξ t q ω₁ / G.fkEventProb ξ t q B else 0) ∧
      (∀ ω₂, ∑ ω₁, π (ω₁, ω₂) = G.fkProb ξ t q ω₂) ∧
      (∑ pr, π pr * ((openCount pr.2 : ℝ) - (openCount pr.1 : ℝ))) ≤
        Real.log (1 / G.fkEventProb ξ b q B) / (4 * (b - a)) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hB_pos : ∀ t ∈ Set.Icc a b, 0 < G.fkEventProb ξ t q B := fun t ht => by
    refine lt_of_lt_of_le hB_pos_b ?_
    have hcomp := G.fkEventProb_mono_param (ξ₁ := ξ) (ξ₂ := ξ) le_rfl
      (ha0.le.trans ht.1) ht.2 hb1.le hq
      (A := fun ω => ¬ B ω) (fun ω₁ ω₂ hle h1 h2 => h1 (hB_dec ω₁ ω₂ hle h2))
    linarith [G.fkEventProb_compl ξ (ha0.le.trans ht.1) (ht.2.trans hb1.le) hq0 B,
              G.fkEventProb_compl ξ (ha0.le.trans hab.le) hb1.le hq0 B]
  let diff (t : ℝ) : ℝ :=
    G.fkExpect ξ t q (fun ω => (openCount ω : ℝ)) -
      (∑ ω, if B ω then G.fkProb ξ t q ω * (openCount ω : ℝ) else 0) / G.fkEventProb ξ t q B
  have hsub_Ioo : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun t ht => ⟨lt_of_lt_of_le ha0 ht.1, lt_of_le_of_lt ht.2 hb1⟩
  have hcont_P : ContinuousOn (fun t => G.fkEventProb ξ t q B) (Set.Icc a b) := by
    have heq : (fun t => G.fkEventProb ξ t q B) =
        (fun t => G.fkExpect ξ t q (fun ω => if B ω then (1 : ℝ) else 0)) := by
      funext t; unfold fkEventProb fkExpect
      exact Finset.sum_congr rfl fun ω _ => by by_cases h : B ω <;> simp [h]
    rw [heq]; exact (G.continuousOn_fkExpect ξ hq0 _).mono hsub_Ioo
  have hcont_num : ContinuousOn (fun t => ∑ ω, if B ω then G.fkProb ξ t q ω * (openCount ω : ℝ) else 0)
      (Set.Icc a b) := by
    have heq : (fun t => ∑ ω, if B ω then G.fkProb ξ t q ω * (openCount ω : ℝ) else 0) =
        (fun t => G.fkExpect ξ t q (fun ω => if B ω then (openCount ω : ℝ) else 0)) := by
      funext t; unfold fkExpect; exact Finset.sum_congr rfl fun ω _ => by by_cases h : B ω <;> simp [h]
    rw [heq]; exact (G.continuousOn_fkExpect ξ hq0 _).mono hsub_Ioo
  have hcont_diff : ContinuousOn diff (Set.Icc a b) :=
    ((G.continuousOn_fkExpect ξ hq0 _).mono hsub_Ioo).sub
      (hcont_num.div hcont_P fun t ht => (hB_pos t ht).ne')
  obtain ⟨t, ht, hdt⟩ := exists_param_le_avg_integral hab hcont_diff
    (fk_cond_dec_integrated_diff G ξ ha0 hab.le hb1 hq B hB_dec hB_pos_b)
  have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
  have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
  have hBt : 0 < G.fkEventProb ξ t q B := hB_pos t ht
  let μ (ω : Config E) : ℝ := if B ω then G.fkProb ξ t q ω / G.fkEventProb ξ t q B else 0
  let ν (ω : Config E) : ℝ := G.fkProb ξ t q ω
  have hμ_nn : ∀ ω, 0 ≤ μ ω := fun ω => by
    dsimp only [μ]; split_ifs
    · exact div_nonneg (G.fkProb_nonneg ξ ht0.le ht1.le hq0 ω) hBt.le
    · exact le_rfl
  have hν_nn : ∀ ω, 0 ≤ ν ω := fun ω => G.fkProb_nonneg ξ ht0.le ht1.le hq0 ω
  have hμ_sum : ∑ ω, μ ω = 1 := by
    dsimp only [μ]
    calc (∑ ω, if B ω then G.fkProb ξ t q ω / G.fkEventProb ξ t q B else 0)
        = (∑ ω, if B ω then G.fkProb ξ t q ω else 0) / G.fkEventProb ξ t q B := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ = G.fkEventProb ξ t q B / G.fkEventProb ξ t q B := by
          congr 1; unfold fkEventProb; exact Finset.sum_congr rfl fun _ _ => by congr 1
      _ = 1 := div_self hBt.ne'
  have hν_sum : ∑ ω, ν ω = 1 := G.sum_fkProb_eq_one ξ ht0.le ht1.le hq0
  have hZ : 0 < G.fkZ ξ t q := G.fkZ_pos ξ ht0 ht1 hq0
  have hcond : HolleyCond μ ν := fun ω₁ ω₂ => by
    dsimp only [μ, ν]
    by_cases h1 : B ω₁
    · have hmin : B (cfgMin ω₁ ω₂) :=
        hB_dec (cfgMin ω₁ ω₂) ω₁ (fun e he => by simp only [cfgMin, Bool.and_eq_true] at he; exact he.1) h1
      rw [if_pos h1, if_pos hmin]
      unfold fkProb
      have hden_pos : 0 < G.fkZ ξ t q * G.fkZ ξ t q * G.fkEventProb ξ t q B :=
        mul_pos (mul_pos hZ hZ) hBt
      have hLHS : G.fkWeight ξ t q ω₁ / G.fkZ ξ t q / G.fkEventProb ξ t q B *
            (G.fkWeight ξ t q ω₂ / G.fkZ ξ t q) =
          G.fkWeight ξ t q ω₁ * G.fkWeight ξ t q ω₂ / (G.fkZ ξ t q * G.fkZ ξ t q * G.fkEventProb ξ t q B) := by field_simp
      have hRHS : G.fkWeight ξ t q (cfgMax ω₁ ω₂) / G.fkZ ξ t q *
            (G.fkWeight ξ t q (cfgMin ω₁ ω₂) / G.fkZ ξ t q / G.fkEventProb ξ t q B) =
          G.fkWeight ξ t q (cfgMax ω₁ ω₂) * G.fkWeight ξ t q (cfgMin ω₁ ω₂) /
            (G.fkZ ξ t q * G.fkZ ξ t q * G.fkEventProb ξ t q B) := by field_simp
      rw [hLHS, hRHS]
      exact div_le_div_of_nonneg_right (G.fkWeight_holley le_rfl ht0 le_rfl ht1 hq ω₁ ω₂) hden_pos.le
    · rw [if_neg h1, zero_mul]
      exact mul_nonneg (G.fkProb_nonneg ξ ht0.le ht1.le hq0 _) (by
        split_ifs
        · exact div_nonneg (G.fkProb_nonneg ξ ht0.le ht1.le hq0 _) hBt.le
        · exact le_rfl)
  obtain ⟨π, hnn, hsum, hsupp, hm1, hm2⟩ := holley_monotone_coupling hμ_nn hν_nn hμ_sum hν_sum hcond
  have hexp_eq : (∑ pr, π pr * ((openCount pr.2 : ℝ) - (openCount pr.1 : ℝ))) = diff t := by
    have h1 : (∑ pr, π pr * (openCount pr.2 : ℝ)) = G.fkExpect ξ t q (fun ω => (openCount ω : ℝ)) := by
      rw [Fintype.sum_prod_type_right]; unfold fkExpect
      exact Finset.sum_congr rfl fun ω₂ _ => by
        dsimp only; rw [← Finset.sum_mul, hm2]
    have h2 : (∑ pr, π pr * (openCount pr.1 : ℝ)) =
        (∑ ω, if B ω then G.fkProb ξ t q ω * (openCount ω : ℝ) else 0) / G.fkEventProb ξ t q B := by
      rw [Fintype.sum_prod_type, Finset.sum_div]
      exact Finset.sum_congr rfl fun ω₁ _ => by
        dsimp only; rw [← Finset.sum_mul, hm1]; dsimp only [μ]; split_ifs <;> ring
    have hsub : (∑ pr, π pr * ((openCount pr.2 : ℝ) - (openCount pr.1 : ℝ))) =
        (∑ pr, π pr * (openCount pr.2 : ℝ)) - (∑ pr, π pr * (openCount pr.1 : ℝ)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsub, h1, h2]
  refine ⟨t, π, ht, hBt, hnn, hsum, hsupp, hm1, hm2, ?_⟩
  rw [hexp_eq]
  refine hdt.trans_eq ?_; field_simp

end HolleyCoupling

/-! ### 2. Density deficit threshold `r(T)` (`\eqref{density}`) -/

section DeficitThreshold

/-- Restriction of a configuration on `Box d N` to `Box d T` (`T ≤ N`). -/
def resBoxCfg {d T N : ℕ} (hTN : T ≤ N)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)}) :
    Config {e : LatticeEdge d // e ∈ inducedEdges (Box d T)} :=
  fun e => ω ⟨e.1, by
    rcases Finset.mem_filter.mp e.2 with ⟨hp, hd⟩
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat hTN h1, h2⟩,
      Box_subset_Box_lat hTN hd⟩⟩

/-- Predicate: `x ∈ Box d T` is connected to `innerBoundary (Box d T)` inside `Box d T`. -/
noncomputable def hasArmInBox {d T : ℕ}
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d T)})
    (x : {w : Site d // w ∈ Box d T}) : Prop :=
  ∃ y : {w : Site d // w ∈ Box d T}, y.1 ∈ innerBoundary (Box d T) ∧
    (regionGraph (Box d T)).connRel freePartition ω x y

/-- Number of sites `x ∈ Box d s` connected to `∂B_T` inside `B_T` (`s ≤ T`). -/
noncomputable def armCountInBox {d s T : ℕ} (hsT : s ≤ T)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d T)}) : ℕ :=
  letI : DecidablePred (hasArmInBox ω) := Classical.decPred _
  ((Box d s).attach.filter fun x => hasArmInBox ω ⟨x.1, Box_subset_Box_lat hsT x.2⟩).card

lemma hasArmInBox_mono {d T : ℕ}
    {ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d T)}} (hle : ω₁ ≤ ω₂)
    {x : {w : Site d // w ∈ Box d T}} (h : hasArmInBox ω₁ x) :
    hasArmInBox ω₂ x := by
  obtain ⟨y, hyb, hcr⟩ := h
  exact ⟨y, hyb, connRel_mono_cfg (regionGraph (Box d T)) freePartition hle hcr⟩

lemma armCountInBox_mono {d s T : ℕ} (hsT : s ≤ T)
    {ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d T)}} (hle : ω₁ ≤ ω₂) :
    armCountInBox hsT ω₁ ≤ armCountInBox hsT ω₂ := by
  classical
  unfold armCountInBox
  exact Finset.card_le_card fun x hx => by
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hasArmInBox_mono hle hx.2⟩

/-- Finite-volume deficit event: fewer than `u * |B_s|` sites in `B_s` reach `∂B_T` in `B_T`. -/
def deficitEvent {d s T N : ℕ} (hsT : s ≤ T) (hTN : T ≤ N) (u : ℝ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)}) : Prop :=
  (armCountInBox hsT (resBoxCfg hTN ω) : ℝ) < u * ((Box d s).card : ℝ)

lemma deficitEvent_dec {d s T N : ℕ} (hsT : s ≤ T) (hTN : T ≤ N) (u : ℝ) :
    ∀ ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d N)},
      ω₁ ≤ ω₂ → deficitEvent hsT hTN u ω₂ → deficitEvent hsT hTN u ω₁ := by
  intro ω₁ ω₂ hle h2
  have hle' : resBoxCfg hTN ω₁ ≤ resBoxCfg hTN ω₂ := fun e he => hle _ he
  have hcnt : (armCountInBox hsT (resBoxCfg hTN ω₁) : ℝ) ≤ (armCountInBox hsT (resBoxCfg hTN ω₂) : ℝ) := by
    exact_mod_cast armCountInBox_mono hsT hle'
  exact lt_of_le_of_lt hcnt h2

/-- Infinite-volume wired deficit probability `sup_{N ≥ T} φ^1_{B_N, p, q}(deficitEvent)`. -/
noncomputable def infDeficitProb (d s T : ℕ) (u p q : ℝ) : ℝ :=
  if h : s ≤ T then
    sSup {r : ℝ | ∃ N : ℕ, T ≤ N ∧
      ∃ hTN : T ≤ N,
        r = (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q
              (deficitEvent h hTN u)}
  else 0

lemma fkEventProb_deficit_le_inf {d s T N : ℕ} (hsT : s ≤ T) (hTN : T ≤ N)
    {u p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) :
    (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q
      (deficitEvent hsT hTN u) ≤
    infDeficitProb d s T u p q := by
  unfold infDeficitProb; rw [dif_pos hsT]
  refine le_csSup ⟨1, ?_⟩ ⟨N, hTN, hTN, rfl⟩
  rintro _ ⟨M, _, hTM, rfl⟩
  exact (regionGraph (Box d M)).fkEventProb_le_one _ hp0 hp1 hq0 _

lemma exists_N_deficit_ge_half {d s T : ℕ} (hsT : s ≤ T) {u p q ε : ℝ}
    (hε : 0 < ε) (hgt : ε < infDeficitProb d s T u p q) :
    ∃ (N : ℕ) (hTN : T ≤ N),
      ε / 2 < (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q
        (deficitEvent hsT hTN u) := by
  unfold infDeficitProb at hgt; rw [dif_pos hsT] at hgt
  have hne : {r : ℝ | ∃ N : ℕ, T ≤ N ∧ ∃ hTN : T ≤ N,
      r = (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q
            (deficitEvent hsT hTN u)}.Nonempty := ⟨_, T, le_rfl, le_rfl, rfl⟩
  obtain ⟨r, ⟨N, _, hTN, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne (by linarith : ε / 2 < sSup _)
  exact ⟨N, hTN, hr⟩

/-- Definition of `r(T)` (`\eqref{density}`): the least integer `s ∈ [⌈T^a⌉, ⌊T/2⌋]`
such that `infDeficitProb d s T u p₀ q ≤ exp(-(log T)^2)`, or `⌊T/2⌋ + 1` if none exists. -/
noncomputable def rScale (d : ℕ) (a u p₀ q : ℝ) (T : ℕ) : ℕ :=
  letI := Classical.propDecidable
  let S := (Finset.range (T / 2 + 1)).filter fun s =>
    Nat.ceil ((T : ℝ) ^ a) ≤ s ∧ s ≤ T / 2 ∧
    infDeficitProb d s T u p₀ q ≤ Real.exp (-(Real.log (T : ℝ)) ^ 2)
  if h : S.Nonempty then S.min' h else T / 2 + 1

lemma rScale_ge_ceil (d : ℕ) (a u p₀ q : ℝ) (T : ℕ) (hsmall : Nat.ceil ((T : ℝ) ^ a) ≤ T / 2 + 1) :
    Nat.ceil ((T : ℝ) ^ a) ≤ rScale d a u p₀ q T := by
  classical
  unfold rScale; dsimp only; split_ifs with h
  · have hm := Finset.min'_mem _ h
    simp only [Finset.mem_filter] at hm; exact hm.2.1
  · exact hsmall

lemma rScale_le_half_succ (d : ℕ) (a u p₀ q : ℝ) (T : ℕ) :
    rScale d a u p₀ q T ≤ T / 2 + 1 := by
  classical
  unfold rScale; dsimp only; split_ifs with h
  · have hm := Finset.min'_mem _ h
    simp only [Finset.mem_filter] at hm; omega
  · exact le_rfl

lemma infDeficitProb_gt_of_lt_rScale {d s T : ℕ} {a u p₀ q : ℝ}
    (hs1 : Nat.ceil ((T : ℝ) ^ a) ≤ s) (hs2 : s < rScale d a u p₀ q T) :
    Real.exp (-(Real.log (T : ℝ)) ^ 2) < infDeficitProb d s T u p₀ q := by
  by_contra hle; push Not at hle
  have hs_half : s ≤ T / 2 := by
    have := rScale_le_half_succ d a u p₀ q T; omega
  have hlt_rg : s < T / 2 + 1 := by omega
  unfold rScale at hs2; dsimp only at hs2
  letI := Classical.propDecidable
  have hmem : s ∈ (Finset.range (T / 2 + 1)).filter (fun s =>
      Nat.ceil ((T : ℝ) ^ a) ≤ s ∧ s ≤ T / 2 ∧
      infDeficitProb d s T u p₀ q ≤ Real.exp (-(Real.log (T : ℝ)) ^ 2)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_rg, hs1, hs_half, hle⟩
  rw [dite_eq_left ⟨s, hmem⟩] at hs2
  exact absurd (Finset.min'_le _ s hmem) (not_le.mpr hs2)

lemma infDeficitProb_le_of_rScale_le_half {d T : ℕ} {a u p₀ q : ℝ}
    (hr : rScale d a u p₀ q T ≤ T / 2) :
    infDeficitProb d (rScale d a u p₀ q T) T u p₀ q ≤ Real.exp (-(Real.log (T : ℝ)) ^ 2) := by
  unfold rScale at hr ⊢; dsimp only at hr ⊢
  letI := Classical.propDecidable
  split_ifs with h
  · have hm := Finset.min'_mem _ h
    simp only [Finset.mem_filter] at hm; exact hm.2.2.2
  · rw [dif_neg h] at hr; exact absurd hr (Nat.not_succ_le_self (T / 2))

end DeficitThreshold

/-! ### 3. Deficits: Cauchy–Schwarz, exterior exploration, and axial step (`\eqref{step}`) -/

section Deficits

/-- Every site `x` that has an arm to `∂B_T` in `ω₂` but NOT in `ω₁ ≤ ω₂` lies in a
connected component of `ω₁` inside `B_T` that avoids `∂B_T` and is incident to at least one
changed edge (`ω₁ e = false ∧ ω₂ e = true`). -/
lemma lost_arm_incident_changed {d T : ℕ}
    {ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d T)}} (hle : ω₁ ≤ ω₂)
    {x : {w : Site d // w ∈ Box d T}}
    (h2 : hasArmInBox ω₂ x) (h1 : ¬ hasArmInBox ω₁ x) :
    ∃ e : {e : LatticeEdge d // e ∈ inducedEdges (Box d T)},
      ω₁ e = false ∧ ω₂ e = true ∧
      ((regionGraph (Box d T)).connRel freePartition ω₁ x ((regionGraph (Box d T)).src e) ∨
       (regionGraph (Box d T)).connRel freePartition ω₁ x ((regionGraph (Box d T)).dst e)) := by
  obtain ⟨y, hyb, hcr⟩ := h2
  -- Use `Relation.ReflTransGen` of the symmetric one-step relation.
  let step (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d T)})
      (u v : {w : Site d // w ∈ Box d T}) : Prop :=
    ∃ e : {e : LatticeEdge d // e ∈ inducedEdges (Box d T)},
      ω e = true ∧
      ((u = (regionGraph (Box d T)).src e ∧ v = (regionGraph (Box d T)).dst e) ∨
       (u = (regionGraph (Box d T)).dst e ∧ v = (regionGraph (Box d T)).src e))
  have hrtg_of_eqv : ∀ {ω} {u v : {w : Site d // w ∈ Box d T}},
      (regionGraph (Box d T)).connRel freePartition ω u v → Relation.ReflTransGen (step ω) u v := by
    intro ω u v hr; induction hr with
    | rel a b hab =>
      rcases hab with rfl | ⟨e, he, hend⟩
      · exact Relation.ReflTransGen.refl
      · rcases hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨ha.symm, hb.symm⟩⟩
        · exact Relation.ReflTransGen.single ⟨e, he, Or.inr ⟨hb.symm, ha.symm⟩⟩
    | refl _ => exact Relation.ReflTransGen.refl
    | symm _ _ _ ih =>
      clear * - ih; induction ih with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih' =>
        obtain ⟨e, he, hend⟩ := hst
        rcases hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨e, he, Or.inr ⟨hb, ha⟩⟩) ih'
        · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨hb, ha⟩⟩) ih'
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  have heqv_of_rtg : ∀ {ω} {u v : {w : Site d // w ∈ Box d T}},
      Relation.ReflTransGen (step ω) u v → (regionGraph (Box d T)).connRel freePartition ω u v := by
    intro ω u v hr; induction hr with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hst ih =>
      obtain ⟨e, he, hend⟩ := hst
      rcases hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, Or.inl ⟨ha.symm, hb.symm⟩⟩))
      · exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, Or.inr ⟨hb.symm, ha.symm⟩⟩))
  have hrtg_walk : ∀ {a b : {w : Site d // w ∈ Box d T}},
      Relation.ReflTransGen (step ω₂) a b →
      Relation.ReflTransGen (step ω₁) a b ∨
      ∃ e : {e : LatticeEdge d // e ∈ inducedEdges (Box d T)},
        ω₁ e = false ∧ ω₂ e = true ∧
        ((regionGraph (Box d T)).connRel freePartition ω₁ a ((regionGraph (Box d T)).src e) ∨
         (regionGraph (Box d T)).connRel freePartition ω₁ a ((regionGraph (Box d T)).dst e)) := by
    intro a b hr; induction hr with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail c d' _ hst ih =>
      rcases ih with hc | hchg
      · obtain ⟨e, he2, hend⟩ := hst
        by_cases he1 : ω₁ e = true
        · exact Or.inl (hc.tail ⟨e, he1, hend⟩)
        · right; refine ⟨e, Bool.eq_false_iff.mpr he1, he2, ?_⟩
          rcases hend with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl (heqv_of_rtg hc)
          · exact Or.inr (heqv_of_rtg hc)
      · exact Or.inr hchg
  rcases hrtg_walk (hrtg_of_eqv hcr) with hok | hchg
  · exact (h1 ⟨y, hyb, heqv_of_rtg hok⟩).elim
  · exact hchg

/-- Deterministic Cauchy–Schwarz inequality for lost-arm sites in `B_s`:
if `ω₁ ≤ ω₂`, let `M` be the number of sites in `B_s` that lose their arm to `∂B_T`,
`K = 2 * (openCount ω₂ - openCount ω₁)`, and `Q(ω₁)` be the number of ordered pairs
`(x, y) ∈ B_s × B_s` connected in `ω₁` inside `B_T` with neither connected to `∂B_T`.
Then `M^2 ≤ K * Q(ω₁)`. -/
lemma lost_arm_cs_det {d s T : ℕ} (hsT : s ≤ T)
    {ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d T)}} (hle : ω₁ ≤ ω₂) :
    letI : DecidablePred (hasArmInBox ω₁) := Classical.decPred _
    letI : DecidablePred (hasArmInBox ω₂) := Classical.decPred _
    letI : DecidableRel ((regionGraph (Box d T)).connRel freePartition ω₁) := Classical.decRel _
    let M : ℝ := (((Box d s).attach.filter fun x =>
      hasArmInBox ω₂ ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ∧
      ¬ hasArmInBox ω₁ ⟨x.1, Box_subset_Box_lat hsT x.2⟩).card : ℝ)
    let K : ℝ := 2 * ((openCount ω₂ : ℝ) - (openCount ω₁ : ℝ))
    let Q : ℝ := (((Box d s).attach ×ˢ (Box d s).attach).filter
      fun (pr : {w : Site d // w ∈ Box d s} × {w : Site d // w ∈ Box d s}) =>
      ¬ hasArmInBox ω₁ ⟨pr.1.1, Box_subset_Box_lat hsT pr.1.2⟩ ∧
      (regionGraph (Box d T)).connRel freePartition ω₁
        ⟨pr.1.1, Box_subset_Box_lat hsT pr.1.2⟩
        ⟨pr.2.1, Box_subset_Box_lat hsT pr.2.2⟩).card
    M ^ 2 ≤ K * Q := by
  classical
  let G := regionGraph (Box d T)
  let lost := (Box d s).attach.filter fun x =>
    hasArmInBox ω₂ ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ∧
    ¬ hasArmInBox ω₁ ⟨x.1, Box_subset_Box_lat hsT x.2⟩
  let chg := Finset.univ.filter fun e : {e : LatticeEdge d // e ∈ inducedEdges (Box d T)} =>
    ω₁ e = false ∧ ω₂ e = true
  have hchg_card : (chg.card : ℝ) = (openCount ω₂ : ℝ) - (openCount ω₁ : ℝ) := by
    let o1 := Finset.univ.filter fun e => ω₁ e = true
    let o2 := Finset.univ.filter fun e => ω₂ e = true
    have hsub : o1 ⊆ o2 := fun e he => by
      rw [Finset.mem_filter] at he ⊢; exact ⟨he.1, hle e he.2⟩
    have hsd : chg = o2 \ o1 := by
      ext e; simp only [chg, o1, o2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      cases ω₁ e <;> cases ω₂ e <;> decide
    have hcard : chg.card + o1.card = o2.card := by
      rw [hsd]; exact Finset.card_sdiff_add_card_eq_card hsub
    have : (chg.card : ℝ) + (o1.card : ℝ) = (o2.card : ℝ) := by exact_mod_cast hcard
    unfold openCount; linarith
  -- Index candidate endpoints by `ι = chg × Bool`.
  let ep (p : {e : LatticeEdge d // e ∈ inducedEdges (Box d T)} × Bool) : {w : Site d // w ∈ Box d T} :=
    if p.2 then G.dst p.1 else G.src p.1
  let compOf (p : {e : LatticeEdge d // e ∈ inducedEdges (Box d T)} × Bool) :
      Finset {w : Site d // w ∈ Box d s} :=
    (Box d s).attach.filter fun x =>
      ¬ hasArmInBox ω₁ ⟨x.1, Box_subset_Box_lat hsT x.2⟩ ∧
      G.connRel freePartition ω₁ ⟨x.1, Box_subset_Box_lat hsT x.2⟩ (ep p)
  -- Map each `p ∈ chg × Bool` to `compOf p` and take `classes := idx.image compOf`.
  -- Because `G.connRel` is an equivalence relation, distinct `compOf p` are pairwise disjoint.
  let idx := chg ×ˢ (Finset.univ : Finset Bool)
  let classes := idx.image compOf
  have hdisj : Set.PairwiseDisjoint (classes : Set (Finset {w : Site d // w ∈ Box d s})) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hC₁ hC₂
    obtain ⟨p₁, _, rfl⟩ := hC₁; obtain ⟨p₂, _, rfl⟩ := hC₂
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
    change x ∈ compOf p₁ at hx₁; change x ∈ compOf p₂ at hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    have heq_ep : G.connRel freePartition ω₁ (ep p₁) (ep p₂) :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hx₁.2.2) hx₂.2.2
    ext y; simp only [compOf, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, Relation.EqvGen.trans _ _ _ h3 heq_ep⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, Relation.EqvGen.trans _ _ _ h3 (Relation.EqvGen.symm _ _ heq_ep)⟩
  have hlost_sub : lost ⊆ classes.biUnion id := fun x hx => by
    have hxm := Finset.mem_filter.mp hx
    have hxs := hxm.1; have h2 := hxm.2.1; have h1 := hxm.2.2
    obtain ⟨e, hf, ht, hend⟩ := lost_arm_incident_changed hle h2 h1
    have he_mem : e ∈ chg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, ht⟩
    rw [Finset.mem_biUnion]
    rcases hend with hs | hd
    · refine ⟨compOf (e, false), Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨he_mem, Finset.mem_univ _⟩), ?_⟩
      exact Finset.mem_filter.mpr ⟨hxs, h1, hs⟩
    · refine ⟨compOf (e, true), Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨he_mem, Finset.mem_univ _⟩), ?_⟩
      exact Finset.mem_filter.mpr ⟨hxs, h1, hd⟩
  have hM_le : (lost.card : ℝ) ≤ ∑ C ∈ classes, (C.card : ℝ) := by
    have h1 : lost.card ≤ (classes.biUnion id).card := Finset.card_le_card hlost_sub
    have h2 : (classes.biUnion id).card = ∑ C ∈ classes, C.card := Finset.card_biUnion hdisj
    exact_mod_cast (h1.trans_eq h2)
  have hcard_le : (classes.card : ℝ) ≤ 2 * ((openCount ω₂ : ℝ) - (openCount ω₁ : ℝ)) := by
    have h1 : classes.card ≤ idx.card := Finset.card_image_le
    have h2 : idx.card = 2 * chg.card := by
      simp [idx, Finset.card_product, mul_comm]
    have h3 : (classes.card : ℝ) ≤ 2 * (chg.card : ℝ) := by exact_mod_cast (h1.trans_eq h2)
    linarith [hchg_card]
  have hQ_ge : ∑ C ∈ classes, (C.card : ℝ) ^ 2 ≤
      (((Box d s).attach ×ˢ (Box d s).attach).filter fun pr =>
        ¬ hasArmInBox ω₁ ⟨pr.1.1, Box_subset_Box_lat hsT pr.1.2⟩ ∧
        G.connRel freePartition ω₁
          ⟨pr.1.1, Box_subset_Box_lat hsT pr.1.2⟩
          ⟨pr.2.1, Box_subset_Box_lat hsT pr.2.2⟩).card := by
    have hdisj_sq : Set.PairwiseDisjoint (classes : Set (Finset {w : Site d // w ∈ Box d s}))
        (fun C => C ×ˢ C) := fun C₁ h1 C₂ h2 hne =>
      Finset.disjoint_left.mpr fun pr hp1 hp2 =>
        Finset.disjoint_left.mp (hdisj h1 h2 hne) (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1
    have hsub_sq : classes.biUnion (fun C => C ×ˢ C) ⊆
        ((Box d s).attach ×ˢ (Box d s).attach).filter fun pr =>
          ¬ hasArmInBox ω₁ ⟨pr.1.1, Box_subset_Box_lat hsT pr.1.2⟩ ∧
          G.connRel freePartition ω₁
            ⟨pr.1.1, Box_subset_Box_lat hsT pr.1.2⟩
            ⟨pr.2.1, Box_subset_Box_lat hsT pr.2.2⟩ := by
      intro pr hpr
      rw [Finset.mem_biUnion] at hpr
      obtain ⟨C, hC, hmem⟩ := hpr
      rw [Finset.mem_image] at hC; obtain ⟨p, _, rfl⟩ := hC
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
      rw [Finset.mem_filter] at h1 h2 ⊢
      exact ⟨Finset.mem_product.mpr ⟨h1.1, h2.1⟩, h1.2.1,
        Relation.EqvGen.trans _ _ _ h1.2.2 (Relation.EqvGen.symm _ _ h2.2.2)⟩
    have hsum_nat : ∑ C ∈ classes, C.card ^ 2 = (classes.biUnion (fun C => C ×ˢ C)).card := by
      rw [Finset.card_biUnion hdisj_sq]
      exact Finset.sum_congr rfl fun C _ => by rw [Finset.card_product, sq]
    have hnat : ∑ C ∈ classes, C.card ^ 2 ≤ _ := hsum_nat.le.trans (Finset.card_le_card hsub_sq)
    exact_mod_cast hnat
  calc (lost.card : ℝ) ^ 2
      ≤ (2 * ((openCount ω₂ : ℝ) - (openCount ω₁ : ℝ))) * ∑ C ∈ classes, (C.card : ℝ) ^ 2 :=
        deficit_cs_finite classes (fun C => (C.card : ℝ)) (Nat.cast_nonneg _) hM_le hcard_le
    _ ≤ (2 * ((openCount ω₂ : ℝ) - (openCount ω₁ : ℝ))) * _ :=
        mul_le_mul_of_nonneg_left hQ_ge (by
          have : (openCount ω₁ : ℝ) ≤ (openCount ω₂ : ℝ) := by exact_mod_cast openCount_le_of_le hle
          linarith)

/-- If a boundary partition `ξ` of a finite graph `G` acts as the identity outside a vertex set
`K`, and no edge of `G` touches `K`, then `G.fkProb ξ p q = G.fkProb freePartition p q`. -/
lemma fkProb_eq_free_of_disjoint {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) (K : Finset V)
    (hξ_id : ∀ u v : V, ξ.r u v → u = v ∨ (u ∈ K ∧ v ∈ K))
    (hE_disj : ∀ e : E, G.src e ∉ K ∧ G.dst e ∉ K)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (ω : Config E) :
    G.fkProb ξ p q ω = G.fkProb freePartition p q ω := by
  classical
  have hcomp_shift : ∀ σ : Config E,
      G.compCount ξ σ + K.card =
      G.compCount freePartition σ + (Finset.univ.filter fun c : Quotient ξ =>
        ∀ u : V, Quotient.mk ξ u = c → u ∈ K).card := by
    intro σ
    let Qe := Quotient (G.connSetoid ξ σ)
    let Qf := Quotient (G.connSetoid freePartition σ)
    have hstay_e : ∀ u v : V, G.connRel ξ σ u v → (u ∈ K ↔ v ∈ K) := by
      intro u v hr; induction hr with
      | rel a b hab =>
        rcases hab with hξ | ⟨e, _, hend⟩
        · rcases hξ_id a b hξ with rfl | ⟨ha, hb⟩
          · exact Iff.rfl
          · exact ⟨fun _ => hb, fun _ => ha⟩
        · have ⟨hs, hd⟩ := hE_disj e
          rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨fun h => (hs h).elim, fun h => (hd h).elim⟩
          · exact ⟨fun h => (hd h).elim, fun h => (hs h).elim⟩
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
    have hfree_iff : ∀ u v : V, u ∉ K → (G.connRel ξ σ u v ↔ G.connRel freePartition σ u v) := by
      intro u v hu; constructor
      · intro hr
        have h : ∀ a b : V, G.connRel ξ σ a b → (a ∉ K ↔ b ∉ K) ∧ (a ∉ K → G.connRel freePartition σ a b) := by
          intro a b hr'; induction hr' with
          | rel c d' hcd =>
            rcases hcd with hξ | ⟨e, he, hend⟩
            · rcases hξ_id c d' hξ with rfl | ⟨hc, hd'⟩
              · exact ⟨Iff.rfl, fun _ => Relation.EqvGen.refl _⟩
              · exact ⟨⟨fun h => (h hc).elim, fun h => (h hd').elim⟩, fun h => (h hc).elim⟩
            · have ⟨hs, hd⟩ := hE_disj e
              rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨⟨fun _ => hd, fun _ => hs⟩, fun _ => Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)⟩
              · exact ⟨⟨fun _ => hs, fun _ => hd⟩, fun _ => Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩)⟩
          | refl _ => exact ⟨Iff.rfl, fun _ => Relation.EqvGen.refl _⟩
          | symm _ _ _ ih => exact ⟨ih.1.symm, fun hb => Relation.EqvGen.symm _ _ (ih.2 (ih.1.mpr hb))⟩
          | trans _ _ _ _ _ i1 i2 => exact ⟨i1.1.trans i2.1, fun ha => Relation.EqvGen.trans _ _ _ (i1.2 ha) (i2.2 (i1.1.mp ha))⟩
        exact (h u v hr).2 hu
      · exact G.connRel_mono_of_le (fun _ _ h => by rcases h with rfl; exact Setoid.refl _) (fun _ h => h)
    have hK_eq_free : ∀ u v : V, u ∈ K → (G.connRel freePartition σ u v ↔ u = v) := by
      intro u v hu; constructor
      · intro hr
        have h : ∀ a b : V, G.connRel freePartition σ a b → (a ∈ K → a = b) ∧ (b ∈ K → a = b) := by
          intro a b hr'; induction hr' with
          | rel c d' hcd =>
            rcases hcd with rfl | ⟨e, _, hend⟩
            · exact ⟨fun _ => rfl, fun _ => rfl⟩
            · have ⟨hs, hd⟩ := hE_disj e
              rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨fun h => (hs h).elim, fun h => (hd h).elim⟩
              · exact ⟨fun h => (hd h).elim, fun h => (hs h).elim⟩
          | refl _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
          | symm _ _ _ ih => exact ⟨fun h => (ih.2 h).symm, fun h => (ih.1 h).symm⟩
          | trans _ _ _ _ _ i1 i2 =>
            exact ⟨fun ha => (i1.1 ha).trans (i2.1 (i1.1 ha ▸ ha)),
                   fun hc => (i1.2 (i2.2 hc ▸ hc)).trans (i2.2 hc)⟩
        exact (h u v hr).1 hu
      · rintro rfl; exact Relation.EqvGen.refl _
    have hK_eq_ext : ∀ u v : V, u ∈ K → (G.connRel ξ σ u v ↔ ξ.r u v) := by
      intro u v hu; constructor
      · intro hr
        have h : ∀ a b : V, G.connRel ξ σ a b → (a ∈ K → ξ.r a b) ∧ (b ∈ K → ξ.r a b) := by
          intro a b hr'; induction hr' with
          | rel c d' hcd =>
            rcases hcd with hξ | ⟨e, _, hend⟩
            · exact ⟨fun _ => hξ, fun _ => hξ⟩
            · have ⟨hs, hd⟩ := hE_disj e
              rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨fun h => (hs h).elim, fun h => (hd h).elim⟩
              · exact ⟨fun h => (hd h).elim, fun h => (hs h).elim⟩
          | refl _ => exact ⟨fun _ => Setoid.refl _, fun _ => Setoid.refl _⟩
          | symm _ _ _ ih => exact ⟨fun h => Setoid.symm (ih.2 h), fun h => Setoid.symm (ih.1 h)⟩
          | @trans a b c h1 h2 i1 i2 =>
            exact ⟨fun ha => Setoid.trans (i1.1 ha) (i2.1 ((hstay_e a b h1).mp ha)),
                   fun hc => Setoid.trans (i1.2 ((hstay_e b c h2).mpr hc)) (i2.2 hc)⟩
        exact (h u v hr).1 hu
      · intro hξ; exact Relation.EqvGen.rel _ _ (Or.inl hξ)
    let c0 := (Finset.univ.filter fun c : Quotient ξ => ∀ u : V, Quotient.mk ξ u = c → u ∈ K).card
    have he_K : (Finset.univ.filter fun q' : Qe => q'.out ∈ K).card = c0 := by
      refine Finset.card_bij (fun q' _ => Quotient.mk ξ q'.out) ?_ ?_ ?_
      · intro q' hq'; rw [Finset.mem_filter] at hq' ⊢
        refine ⟨Finset.mem_univ _, fun u hu => ?_⟩
        exact (hstay_e u q'.out (Relation.EqvGen.rel _ _ (Or.inl (Quotient.exact hu)))).mpr hq'.2
      · intro q₁ hq₁ q₂ hq₂ heq
        rw [Finset.mem_filter] at hq₁ hq₂
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
        exact Quotient.sound ((hK_eq_ext q₁.out q₂.out hq₁.2).mpr (Quotient.exact heq))
      · intro c hc; rw [Finset.mem_filter] at hc
        have hcout : c.out ∈ K := hc.2 c.out (Quotient.out_eq c)
        have hrel : (Quotient.mk (G.connSetoid ξ σ) c.out).out ∈ K :=
          (hstay_e _ c.out (Quotient.exact (Quotient.out_eq (Quotient.mk (G.connSetoid ξ σ) c.out)))).mpr hcout
        refine ⟨Quotient.mk _ c.out, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel⟩, ?_⟩
        conv_rhs => rw [← Quotient.out_eq c]
        exact Quotient.sound (s := ξ) ((hK_eq_ext _ c.out hrel).mp (Quotient.exact (Quotient.out_eq (Quotient.mk (G.connSetoid ξ σ) c.out))))
    have hf_K : (Finset.univ.filter fun q' : Qf => q'.out ∈ K).card = K.card := by
      refine Finset.card_bij (fun q' _ => q'.out) (fun _ h => (Finset.mem_filter.mp h).2)
        (fun q₁ _ q₂ _ h => by rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, h])
        (fun u hu => by
          have hrel := Quotient.exact (Quotient.out_eq (Quotient.mk (G.connSetoid freePartition σ) u))
          have hout : (Quotient.mk (G.connSetoid freePartition σ) u).out = u :=
            ((hK_eq_free u _ hu).mp (Relation.EqvGen.symm _ _ hrel)).symm
          exact ⟨Quotient.mk (G.connSetoid freePartition σ) u,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hout]; exact hu⟩, hout⟩)
    have hnotK : (Finset.univ.filter fun q' : Qe => q'.out ∉ K).card =
        (Finset.univ.filter fun q' : Qf => q'.out ∉ K).card := by
      refine Finset.card_bij (fun q' _ => Quotient.mk (G.connSetoid freePartition σ) q'.out) ?_ ?_ ?_
      · intro q' hq'; rw [Finset.mem_filter] at hq' ⊢
        refine ⟨Finset.mem_univ _, fun hm => hq'.2 ?_⟩
        have hrel := Quotient.exact (Quotient.out_eq (Quotient.mk (G.connSetoid freePartition σ) q'.out))
        exact (hstay_e q'.out _ ((hfree_iff q'.out _ hq'.2).mpr (Relation.EqvGen.symm _ _ hrel))).mpr hm
      · intro q₁ hq₁ q₂ hq₂ heq
        rw [Finset.mem_filter] at hq₁ hq₂
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
        exact Quotient.sound ((hfree_iff q₁.out q₂.out hq₁.2).mpr (Quotient.exact heq))
      · intro q' hq'; rw [Finset.mem_filter] at hq'
        have hrel := Quotient.exact (Quotient.out_eq (Quotient.mk (G.connSetoid ξ σ) q'.out))
        have hout : (Quotient.mk (G.connSetoid ξ σ) q'.out).out ∉ K := fun hm =>
          hq'.2 ((hstay_e q'.out _ (Relation.EqvGen.symm _ _ hrel)).mpr hm)
        refine ⟨Quotient.mk (G.connSetoid ξ σ) q'.out, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩, ?_⟩
        conv_rhs => rw [← Quotient.out_eq q']
        exact Quotient.sound (s := G.connSetoid freePartition σ) ((hfree_iff _ q'.out hout).mp hrel)
    have hs1 : (Finset.univ.filter fun q' : Qe => q'.out ∈ K).card +
        (Finset.univ.filter fun q' : Qe => q'.out ∉ K).card = G.compCount ξ σ := by
      rw [Finset.card_filter_add_card_filter_not]; rfl
    have hs2 : (Finset.univ.filter fun q' : Qf => q'.out ∈ K).card +
        (Finset.univ.filter fun q' : Qf => q'.out ∉ K).card = G.compCount freePartition σ := by
      rw [Finset.card_filter_add_card_filter_not]; rfl
    omega
  let c0 := (Finset.univ.filter fun c : Quotient ξ => ∀ u : V, Quotient.mk ξ u = c → u ∈ K).card
  have hw : ∀ σ, G.fkWeight ξ p q σ * q ^ K.card = G.fkWeight freePartition p q σ * q ^ c0 := fun σ => by
    unfold fkWeight; rw [mul_assoc, mul_assoc, ← pow_add, hcomp_shift σ, pow_add]; dsimp only [c0]; ring
  have hZ : G.fkZ ξ p q * q ^ K.card = G.fkZ freePartition p q * q ^ c0 := by
    unfold fkZ; rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun σ _ => hw σ
  have hZ1 := G.fkZ_pos ξ hp0 hp1 hq0
  have hZ2 := G.fkZ_pos freePartition hp0 hp1 hq0
  have hqK : q ^ K.card ≠ 0 := (pow_pos hq0 _).ne'
  have hqc : q ^ c0 ≠ 0 := (pow_pos hq0 _).ne'
  have hcross : G.fkWeight ξ p q ω * G.fkZ freePartition p q = G.fkWeight freePartition p q ω * G.fkZ ξ p q := by
    refine mul_right_cancel₀ (mul_ne_zero hqK hqc) ?_
    calc G.fkWeight ξ p q ω * G.fkZ freePartition p q * (q ^ K.card * q ^ c0)
        = (G.fkWeight ξ p q ω * q ^ K.card) * (G.fkZ freePartition p q * q ^ c0) := by ring
      _ = (G.fkWeight freePartition p q ω * q ^ c0) * (G.fkZ ξ p q * q ^ K.card) := by rw [hw ω, ← hZ]
      _ = G.fkWeight freePartition p q ω * G.fkZ ξ p q * (q ^ K.card * q ^ c0) := by ring
  unfold fkProb; rw [div_eq_div_iff hZ1.ne' hZ2.ne']; exact hcross

set_option maxHeartbeats 1200000 in
open scoped Classical in
/-- If `x, y ∈ Box d T` are connected in `Box d T`, `x` does not reach `∂B_T`, and `B_K` is any
predicate of the boundary-connected vertex set `bdySet ω`, then under any boundary partition `ξ`
of `B_T` avoiding `int(B_T)`:
`φ^ξ_{B_T}(B_K (bdySet ω) ∧ ¬ arm(x) ∧ x ↔ y) ≤ φ^ξ_{B_T}(B_K (bdySet ω)) * φ^0_{B_T}(x ↔ y)`. -/
lemma nonbdy_conn_box_le_free {d T : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (x y : {w : Site d // w ∈ Box d T})
    (B_K : Finset {w : Site d // w ∈ Box d T} → Prop)
    (ξ : Setoid {w : Site d // w ∈ Box d T})
    (hξ_bdy : ∀ u v : {w : Site d // w ∈ Box d T}, ξ.r u v →
      u = v ∨ (u.1 ∈ innerBoundary (Box d T) ∧ v.1 ∈ innerBoundary (Box d T))) :
    (regionGraph (Box d T)).fkEventProb ξ p q
      (fun ω => B_K (Finset.univ.filter fun v => hasArmInBox ω v) ∧
        ¬ hasArmInBox ω x ∧ (regionGraph (Box d T)).connRel freePartition ω x y) ≤
    (regionGraph (Box d T)).fkEventProb ξ p q
      (fun ω => B_K (Finset.univ.filter fun v => hasArmInBox ω v)) *
    (regionGraph (Box d T)).fkEventProb freePartition p q
      (fun ω => (regionGraph (Box d T)).connRel freePartition ω x y) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let GT := regionGraph (Box d T)
  let V_T := {w : Site d // w ∈ Box d T}
  let bdySet (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d T)}) : Finset V_T :=
    Finset.univ.filter fun v => hasArmInBox ω v
  let validK : Finset (Finset V_T) :=
    Finset.univ.filter fun K => B_K K ∧ x ∉ K ∧ ∀ v : V_T, v.1 ∈ innerBoundary (Box d T) → v ∈ K
  have hmem_valid : ∀ ω, B_K (bdySet ω) → ¬ hasArmInBox ω x → bdySet ω ∈ validK := fun ω hB hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, by simp [bdySet, hx],
      fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hv, Relation.EqvGen.refl _⟩⟩⟩
  have hper_K : ∀ K ∈ validK,
      GT.fkEventProb ξ p q (fun ω => bdySet ω = K ∧ GT.connRel freePartition ω x y) ≤
      GT.fkEventProb ξ p q (fun ω => bdySet ω = K) *
        GT.fkEventProb freePartition p q (fun ω => GT.connRel freePartition ω x y) := by
    intro K hK
    have ⟨_, _, hx_not, hbdy_sub⟩ := Finset.mem_filter.mp hK
    let E_int : Finset {e : LatticeEdge d // e ∈ inducedEdges (Box d T)} :=
      Finset.univ.filter fun e => GT.src e ∉ K ∧ GT.dst e ∉ K
    have hcut_of_eq : ∀ ω, bdySet ω = K → ∀ e,
        (GT.src e ∈ K ∧ GT.dst e ∉ K) ∨ (GT.src e ∉ K ∧ GT.dst e ∈ K) → ω e = false := by
      intro ω hωK e hcut; by_contra hne; have he : ω e = true := Bool.eq_true_of_not_eq_false hne
      rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨z, hzb, hcr⟩ := (Finset.mem_filter.mp (hωK.symm ▸ h1 : GT.src e ∈ bdySet ω)).2
        exact h2 (hωK ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hzb,
          Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩)) hcr⟩⟩)
      · obtain ⟨z, hzb, hcr⟩ := (Finset.mem_filter.mp (hωK.symm ▸ h2 : GT.dst e ∈ bdySet ω)).2
        exact h1 (hωK ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hzb,
          Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)) hcr⟩⟩)
    have hindep : ∀ ω (σ : Config {e // e ∈ E_int}), bdySet ω = K → bdySet (spliceCfg E_int σ ω) = K := by
      intro ω σ hωK; have hcut := hcut_of_eq ω hωK
      ext v; simp only [bdySet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨z, hzb, hcr⟩
        have hst : ∀ a b : V_T, GT.connRel freePartition (spliceCfg E_int σ ω) a b → (a ∈ K ↔ b ∈ K) := by
          intro a b hr; induction hr with
          | rel u w huw =>
            rcases huw with rfl | ⟨e, he, hend⟩
            · exact Iff.rfl
            · by_contra hdiff
              have hno : e ∉ E_int := fun hin => by
                obtain ⟨hs, hd⟩ := (Finset.mem_filter.mp hin).2
                rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
              have hc : (GT.src e ∈ K ∧ GT.dst e ∉ K) ∨ (GT.src e ∉ K ∧ GT.dst e ∈ K) := by
                rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
              rw [spliceCfg, dite_eq_right hno, hcut e hc] at he; exact Bool.false_ne_true he
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
        exact (hst v z hcr).mpr (hbdy_sub z hzb)
      · intro hvK
        obtain ⟨z, hzb, hcr⟩ := (Finset.mem_filter.mp (hωK.symm ▸ hvK : v ∈ bdySet ω)).2
        have hst : ∀ a b : V_T, GT.connRel freePartition ω a b →
            (a ∈ K ↔ b ∈ K) ∧ (a ∈ K → GT.connRel freePartition (spliceCfg E_int σ ω) a b) := by
          intro a b hr; induction hr with
          | rel u w huw =>
            rcases huw with rfl | ⟨e, he, hend⟩
            · exact ⟨Iff.rfl, fun _ => Relation.EqvGen.refl _⟩
            · have hiff : u ∈ K ↔ w ∈ K := by
                by_contra hdiff
                have hc : (GT.src e ∈ K ∧ GT.dst e ∉ K) ∨ (GT.src e ∉ K ∧ GT.dst e ∈ K) := by
                  rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
                rw [hcut e hc] at he; exact Bool.false_ne_true he
              refine ⟨hiff, fun huK => ?_⟩
              have hno : e ∉ E_int := fun hin => by
                obtain ⟨hs, hd⟩ := (Finset.mem_filter.mp hin).2
                rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hs huK
                · exact hd huK
              exact Relation.EqvGen.rel _ _ (Or.inr ⟨e, by rw [spliceCfg, dite_eq_right hno]; exact he, hend⟩)
          | refl _ => exact ⟨Iff.rfl, fun _ => Relation.EqvGen.refl _⟩
          | symm _ _ _ ih => exact ⟨ih.1.symm, fun hw => Relation.EqvGen.symm _ _ (ih.2 (ih.1.mpr hw))⟩
          | trans _ _ _ _ _ i1 i2 => exact ⟨i1.1.trans i2.1, fun ha => Relation.EqvGen.trans _ _ _ (i1.2 ha) (i2.2 (i1.1.mp ha))⟩
        exact ⟨z, hzb, (hst v z hcr).2 hvK⟩
    have hindep_iff : ∀ ω (σ : Config {e // e ∈ E_int}), bdySet (spliceCfg E_int σ ω) = K ↔ bdySet ω = K := by
      intro ω σ; refine ⟨fun hsp => ?_, hindep ω σ⟩
      have heq : spliceCfg E_int (fun e => ω e.1) (spliceCfg E_int σ ω) = ω := by
        funext e; dsimp only [spliceCfg]; split_ifs <;> rfl
      rw [← heq]; exact hindep _ _ hsp
    have htower := fkExpect_tower_exterior GT ξ E_int hp0 hp1 hq0
      (fun ω => if bdySet ω = K ∧ GT.connRel freePartition ω x y then (1 : ℝ) else 0)
    have hLHS : GT.fkEventProb ξ p q (fun ω => bdySet ω = K ∧ GT.connRel freePartition ω x y) =
        GT.fkExpect ξ p q (fun ω => if bdySet ω = K ∧ GT.connRel freePartition ω x y then (1 : ℝ) else 0) := by
      unfold fkEventProb fkExpect; refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only; by_cases h : bdySet ω = K ∧ GT.connRel freePartition ω x y <;> simp [h]
    rw [hLHS, htower]
    calc GT.fkExpect ξ p q (fun ω => (subEdgeGraph GT E_int).fkExpect (extPartition GT ξ E_int ω) p q
            (fun σ => if bdySet (spliceCfg E_int σ ω) = K ∧ GT.connRel freePartition (spliceCfg E_int σ ω) x y then (1 : ℝ) else 0))
        ≤ GT.fkExpect ξ p q (fun ω =>
            if bdySet ω = K then GT.fkEventProb freePartition p q (fun ω' => GT.connRel freePartition ω' x y) else 0) := by
          unfold fkExpect; refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (GT.fkProb_nonneg _ hp0.le hp1.le hq0 ω)
          dsimp only; by_cases hωK : bdySet ω = K
          · rw [ite_eq_left hωK]; have hcut := hcut_of_eq ω hωK
            have hξ_id : ∀ u v : V_T, (extPartition GT ξ E_int ω).r u v → u = v ∨ (u ∈ K ∧ v ∈ K) := by
              intro u v hr; change Relation.EqvGen _ u v at hr
              induction hr with
              | rel a b hab =>
                rcases hab with hξ | ⟨e, he, hend⟩
                · rcases hξ_bdy a b hξ with rfl | ⟨ha, hb⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hbdy_sub a ha, hbdy_sub b hb⟩
                · have hno : e ∉ E_int := fun hin => by simp [hin] at he
                  simp only [hno, ↓reduceIte] at he
                  have h1 : a ∈ K ∧ b ∈ K := by
                    by_contra hnot; rcases not_and_or.mp hnot with ha | hb
                    · by_cases hb' : b ∈ K
                      · have hc : (GT.src e ∈ K ∧ GT.dst e ∉ K) ∨ (GT.src e ∉ K ∧ GT.dst e ∈ K) := by
                          rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
                        rw [hcut e hc] at he; exact Bool.false_ne_true he
                      · apply hno; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                          rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩⟩
                    · by_cases ha' : a ∈ K
                      · have hc : (GT.src e ∈ K ∧ GT.dst e ∉ K) ∨ (GT.src e ∉ K ∧ GT.dst e ∈ K) := by
                          rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
                        rw [hcut e hc] at he; exact Bool.false_ne_true he
                      · apply hno; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                          rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩⟩
                  exact Or.inr h1
              | refl _ => exact Or.inl rfl
              | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
              | trans _ _ _ _ _ i1 i2 =>
                rcases i1 with rfl | ⟨ha, _⟩
                · exact i2
                · rcases i2 with rfl | ⟨_, hc⟩
                  · exact Or.inr ⟨ha, ‹_›⟩
                  · exact Or.inr ⟨ha, hc⟩
            have hconn_imp : ∀ σ : Config {e // e ∈ E_int},
                GT.connRel freePartition (spliceCfg E_int σ ω) x y →
                (subEdgeGraph GT E_int).connRel freePartition σ x y := by
              intro σ hcr
              have hgen : ∀ a b : V_T, GT.connRel freePartition (spliceCfg E_int σ ω) a b →
                  (a ∉ K ↔ b ∉ K) ∧ (a ∉ K → (subEdgeGraph GT E_int).connRel freePartition σ a b) := by
                intro a b hr; induction hr with
                | rel u w huw =>
                  rcases huw with rfl | ⟨e, he, hend⟩
                  · exact ⟨Iff.rfl, fun _ => Relation.EqvGen.refl _⟩
                  · have hiff : u ∉ K ↔ w ∉ K := by
                      by_contra hdiff
                      have hno : e ∉ E_int := fun hin => by
                        obtain ⟨hs, hd⟩ := (Finset.mem_filter.mp hin).2
                        rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · exact hdiff ⟨fun _ => hd, fun _ => hs⟩
                        · exact hdiff ⟨fun _ => hs, fun _ => hd⟩
                      have hc : (GT.src e ∈ K ∧ GT.dst e ∉ K) ∨ (GT.src e ∉ K ∧ GT.dst e ∈ K) := by
                        rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · by_cases hu' : GT.src e ∈ K
                          · by_cases hw' : GT.dst e ∈ K
                            · exact (hdiff ⟨fun h => (h hu').elim, fun h => (h hw').elim⟩).elim
                            · exact Or.inl ⟨hu', hw'⟩
                          · by_cases hw' : GT.dst e ∈ K
                            · exact Or.inr ⟨hu', hw'⟩
                            · exact (hdiff ⟨fun _ => hw', fun _ => hu'⟩).elim
                        · by_cases hu' : GT.dst e ∈ K
                          · by_cases hw' : GT.src e ∈ K
                            · exact (hdiff ⟨fun h => (h hu').elim, fun h => (h hw').elim⟩).elim
                            · exact Or.inr ⟨hw', hu'⟩
                          · by_cases hw' : GT.src e ∈ K
                            · exact Or.inl ⟨hw', hu'⟩
                            · exact (hdiff ⟨fun _ => hw', fun _ => hu'⟩).elim
                      change (if h : e ∈ E_int then σ ⟨e, h⟩ else ω e) = true at he
                      rw [dite_eq_right hno, hcut e hc] at he; exact Bool.false_ne_true he
                    refine ⟨hiff, fun huK => ?_⟩
                    have hwK := hiff.mp huK
                    have hin : e ∈ E_int := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩⟩
                    rw [spliceCfg, dite_eq_left hin] at he
                    exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e, hin⟩, he, hend⟩)
                | refl _ => exact ⟨Iff.rfl, fun _ => Relation.EqvGen.refl _⟩
                | symm _ _ _ ih => exact ⟨ih.1.symm, fun hw => Relation.EqvGen.symm _ _ (ih.2 (ih.1.mpr hw))⟩
                | trans _ _ _ _ _ i1 i2 => exact ⟨i1.1.trans i2.1, fun ha => Relation.EqvGen.trans _ _ _ (i1.2 ha) (i2.2 (i1.1.mp ha))⟩
              exact (hgen x y hcr).2 hx_not
            have hprob_eq : ∀ σ, (subEdgeGraph GT E_int).fkProb (extPartition GT ξ E_int ω) p q σ =
                (subEdgeGraph GT E_int).fkProb freePartition p q σ :=
              fkProb_eq_free_of_disjoint (subEdgeGraph GT E_int) _ K hξ_id
                (fun e => (Finset.mem_filter.mp e.2).2) hp0 hp1 hq0
            have hfree_le : (subEdgeGraph GT E_int).fkEventProb freePartition p q
                  (fun σ => (subEdgeGraph GT E_int).connRel freePartition σ x y) ≤
                GT.fkEventProb freePartition p q (fun ω' => GT.connRel freePartition ω' x y) := by
              have htow := fkExpect_tower_exterior GT freePartition E_int hp0 hp1 hq0
                (fun ω' => if GT.connRel freePartition ω' x y then (1 : ℝ) else 0)
              have hRHS : GT.fkEventProb freePartition p q (fun ω' => GT.connRel freePartition ω' x y) =
                  GT.fkExpect freePartition p q (fun ω' => if GT.connRel freePartition ω' x y then (1 : ℝ) else 0) := by
                unfold fkEventProb fkExpect; refine Finset.sum_congr rfl fun ω' _ => ?_
                dsimp only; by_cases h : GT.connRel freePartition ω' x y <;> simp [h]
              rw [hRHS, htow]
              calc _ = GT.fkExpect freePartition p q (fun _ =>
                      (subEdgeGraph GT E_int).fkEventProb freePartition p q
                        (fun σ => (subEdgeGraph GT E_int).connRel freePartition σ x y)) := by
                    unfold fkExpect; rw [← Finset.sum_mul, GT.sum_fkProb_eq_one _ hp0.le hp1.le hq0, one_mul]
                _ ≤ _ := Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (by
                    have h1 := (subEdgeGraph GT E_int).fkEventProb_mono_param
                      (ξ₁ := freePartition) (ξ₂ := extPartition GT freePartition E_int ω')
                      (fun _ _ h => by rcases h with rfl; exact (extPartition GT freePartition E_int ω').refl _)
                      hp0.le le_rfl hp1.le hq (A := fun σ => (subEdgeGraph GT E_int).connRel freePartition σ x y)
                      (fun σ₁ σ₂ hle hr => connRel_mono_cfg _ _ hle hr)
                    have h2 : (subEdgeGraph GT E_int).fkEventProb (extPartition GT freePartition E_int ω') p q
                          (fun σ => (subEdgeGraph GT E_int).connRel freePartition σ x y) ≤
                        (subEdgeGraph GT E_int).fkExpect (extPartition GT freePartition E_int ω') p q
                          (fun σ => if GT.connRel freePartition (spliceCfg E_int σ ω') x y then (1 : ℝ) else 0) := by
                      unfold fkEventProb fkExpect; refine Finset.sum_le_sum fun σ _ => ?_
                      dsimp only; by_cases hc : (subEdgeGraph GT E_int).connRel freePartition σ x y
                      · have hlift : ∀ a b : V_T, (subEdgeGraph GT E_int).connRel freePartition σ a b →
                            GT.connRel freePartition (spliceCfg E_int σ ω') a b := by
                          intro a b hr; induction hr with
                          | rel u w huw =>
                            rcases huw with rfl | ⟨e, he, hend⟩
                            · exact Relation.EqvGen.refl _
                            · exact Relation.EqvGen.rel _ _ (Or.inr ⟨e.1, by rw [spliceCfg, dite_eq_left e.2]; exact he, hend⟩)
                          | refl _ => exact Relation.EqvGen.refl _
                          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
                        have hc' := hlift x y hc
                        rw [ite_eq_left hc, ite_eq_left hc', mul_one]
                      · rw [ite_eq_right hc]; by_cases hc' : GT.connRel freePartition (spliceCfg E_int σ ω') x y
                        · rw [ite_eq_left hc', mul_one]; exact (subEdgeGraph GT E_int).fkProb_nonneg _ hp0.le hp1.le hq0 σ
                        · rw [ite_eq_right hc', mul_zero]
                    exact h1.trans h2) (GT.fkProb_nonneg _ hp0.le hp1.le hq0 ω')
            calc _ ≤ (subEdgeGraph GT E_int).fkEventProb (extPartition GT ξ E_int ω) p q
                    (fun σ => (subEdgeGraph GT E_int).connRel freePartition σ x y) := by
                  unfold fkEventProb; refine Finset.sum_le_sum fun σ _ => ?_
                  dsimp only; by_cases hc : bdySet (spliceCfg E_int σ ω) = K ∧ GT.connRel freePartition (spliceCfg E_int σ ω) x y
                  · simp [hc, hconn_imp σ hc.2]
                  · rw [ite_eq_right hc, mul_zero]; split_ifs
                    · exact (subEdgeGraph GT E_int).fkProb_nonneg _ hp0.le hp1.le hq0 σ
                    · rfl
              _ = (subEdgeGraph GT E_int).fkEventProb freePartition p q
                    (fun σ => (subEdgeGraph GT E_int).connRel freePartition σ x y) := by
                  unfold fkEventProb; exact Finset.sum_congr rfl fun σ _ => by rw [hprob_eq σ]
              _ ≤ GT.fkEventProb freePartition p q (fun ω' => GT.connRel freePartition ω' x y) := hfree_le
          · rw [ite_eq_right hωK]
            exact le_of_eq (Finset.sum_eq_zero fun σ _ => by
              rw [ite_eq_right (fun h => hωK ((hindep_iff ω σ).mp h.1)), mul_zero])
      _ = GT.fkEventProb ξ p q (fun ω => bdySet ω = K) *
            GT.fkEventProb freePartition p q (fun ω => GT.connRel freePartition ω x y) := by
          unfold fkExpect fkEventProb; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω _ => ?_
          dsimp only; by_cases h : bdySet ω = K <;> simp [h]
  calc GT.fkEventProb ξ p q (fun ω => B_K (bdySet ω) ∧ ¬ hasArmInBox ω x ∧ GT.connRel freePartition ω x y)
      = ∑ K ∈ validK, GT.fkEventProb ξ p q (fun ω => bdySet ω = K ∧ GT.connRel freePartition ω x y) := by
        unfold fkEventProb; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        dsimp only
        by_cases h : B_K (bdySet ω) ∧ ¬ hasArmInBox ω x ∧ GT.connRel freePartition ω x y
        · rw [ite_eq_left h, Finset.sum_eq_single (bdySet ω)]
          · rw [ite_eq_left ⟨rfl, h.2.2⟩]
          · intro K _ hne; exact ite_eq_right (fun hc => hne hc.1.symm)
          · intro hno; exact (hno (hmem_valid ω h.1 h.2.1)).elim
        · rw [ite_eq_right h]
          exact (Finset.sum_eq_zero fun K hK => ite_eq_right fun hc => h ⟨by
            have hBK := (Finset.mem_filter.mp hK).2.1
            have hc1 : bdySet ω = K := hc.1; exact hc1 ▸ hBK,
            fun ha => (Finset.mem_filter.mp hK).2.2.1 (hc.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩),
            hc.2⟩).symm
    _ ≤ ∑ K ∈ validK, GT.fkEventProb ξ p q (fun ω => bdySet ω = K) *
          GT.fkEventProb freePartition p q (fun ω => GT.connRel freePartition ω x y) := Finset.sum_le_sum hper_K
    _ = (∑ K ∈ validK, GT.fkEventProb ξ p q (fun ω => bdySet ω = K)) *
          GT.fkEventProb freePartition p q (fun ω => GT.connRel freePartition ω x y) := (Finset.sum_mul _ _ _).symm
    _ ≤ GT.fkEventProb ξ p q (fun ω => B_K (bdySet ω)) *
          GT.fkEventProb freePartition p q (fun ω => GT.connRel freePartition ω x y) := by
        refine mul_le_mul_of_nonneg_right ?_ (GT.fkEventProb_nonneg _ hp0.le hp1.le hq0 _)
        calc ∑ K ∈ validK, GT.fkEventProb ξ p q (fun ω => bdySet ω = K)
            = GT.fkEventProb ξ p q (fun ω => bdySet ω ∈ validK) := by
              unfold fkEventProb; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ω _ => ?_
              dsimp only
              by_cases h : bdySet ω ∈ validK
              · rw [ite_eq_left h, Finset.sum_eq_single (bdySet ω)]
                · exact ite_eq_left rfl
                · intro K _ hne; exact ite_eq_right (fun hc => hne hc.symm)
                · intro hno; exact (hno h).elim
              · rw [ite_eq_right h]; exact Finset.sum_eq_zero fun K hK => ite_eq_right (fun hc => h (by change bdySet ω = K at hc; exact hc ▸ hK))
          _ ≤ GT.fkEventProb ξ p q (fun ω => B_K (bdySet ω)) := by
              unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
              by_cases h : bdySet ω ∈ validK
              · rw [ite_eq_left h, ite_eq_left (Finset.mem_filter.mp h).2.1]
              · rw [ite_eq_right h]; split_ifs
                · exact GT.fkProb_nonneg _ hp0.le hp1.le hq0 ω
                · rfl

set_option maxHeartbeats 800000 in
open scoped Classical in
/-- Nonboundary two-point connection probability in `Box d T` inside a larger wired box `Box d N`,
conditioned on any predicate `B_K` of the boundary-connected vertex set `bdySet`. -/
lemma nonbdy_conn_le_free_box_cond {d T N : ℕ} (hTN : T ≤ N) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (x y : {w : Site d // w ∈ Box d T})
    (B_K : Finset {w : Site d // w ∈ Box d T} → Prop) :
    (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q
      (fun ω => B_K (Finset.univ.filter fun v => hasArmInBox (resBoxCfg hTN ω) v) ∧
        ¬ hasArmInBox (resBoxCfg hTN ω) x ∧
        (regionGraph (Box d T)).connRel freePartition (resBoxCfg hTN ω) x y) ≤
    (regionGraph (Box d N)).fkEventProb (wiredPartition (Box d N)) p q
      (fun ω => B_K (Finset.univ.filter fun v => hasArmInBox (resBoxCfg hTN ω) v)) *
    (regionGraph (Box d T)).fkEventProb freePartition p q
      (fun ω => (regionGraph (Box d T)).connRel freePartition ω x y) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let GN := regionGraph (Box d N)
  let GT := regionGraph (Box d T)
  let V_T := {w : Site d // w ∈ Box d T}
  let bdy (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d T)}) : Finset V_T :=
    Finset.univ.filter fun v => hasArmInBox ω v
  let emb (e : {e : LatticeEdge d // e ∈ inducedEdges (Box d T)}) :
      {e : LatticeEdge d // e ∈ inducedEdges (Box d N)} :=
    ⟨e.1, by
      rcases Finset.mem_filter.mp e.2 with ⟨hp, hd⟩
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat hTN h1, h2⟩,
        Box_subset_Box_lat hTN hd⟩⟩
  let S_in : Finset {e : LatticeEdge d // e ∈ inducedEdges (Box d N)} := Finset.univ.image emb
  let eqv : {e // e ∈ S_in} ≃ {e : LatticeEdge d // e ∈ inducedEdges (Box d T)} :=
    (Equiv.ofBijective
      (fun e => (⟨emb e, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : {e // e ∈ S_in}))
      ⟨fun _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h),
       fun ⟨_, h⟩ => by obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h; exact ⟨e, rfl⟩⟩).symm
  have htower := fkExpect_tower_exterior GN (wiredPartition (Box d N)) S_in hp0 hp1 hq0
    (fun ω => if B_K (bdy (resBoxCfg hTN ω)) ∧ ¬ hasArmInBox (resBoxCfg hTN ω) x ∧ GT.connRel freePartition (resBoxCfg hTN ω) x y then (1 : ℝ) else 0)
  have htowerB := fkExpect_tower_exterior GN (wiredPartition (Box d N)) S_in hp0 hp1 hq0
    (fun ω => if B_K (bdy (resBoxCfg hTN ω)) then (1 : ℝ) else 0)
  have hLHS : GN.fkEventProb (wiredPartition (Box d N)) p q
      (fun ω => B_K (bdy (resBoxCfg hTN ω)) ∧ ¬ hasArmInBox (resBoxCfg hTN ω) x ∧ GT.connRel freePartition (resBoxCfg hTN ω) x y) =
      GN.fkExpect (wiredPartition (Box d N)) p q
        (fun ω => if B_K (bdy (resBoxCfg hTN ω)) ∧ ¬ hasArmInBox (resBoxCfg hTN ω) x ∧ GT.connRel freePartition (resBoxCfg hTN ω) x y then (1 : ℝ) else 0) := by
    unfold fkEventProb fkExpect; refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only; by_cases h : B_K (bdy (resBoxCfg hTN ω)) ∧ ¬ hasArmInBox (resBoxCfg hTN ω) x ∧ GT.connRel freePartition (resBoxCfg hTN ω) x y <;> simp [h]
  have hRHSB : GN.fkEventProb (wiredPartition (Box d N)) p q (fun ω => B_K (bdy (resBoxCfg hTN ω))) =
      GN.fkExpect (wiredPartition (Box d N)) p q (fun ω => if B_K (bdy (resBoxCfg hTN ω)) then (1 : ℝ) else 0) := by
    unfold fkEventProb fkExpect; refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only; by_cases h : B_K (bdy (resBoxCfg hTN ω)) <;> simp [h]
  rw [hLHS, htower, hRHSB, htowerB]
  calc GN.fkExpect (wiredPartition (Box d N)) p q (fun ω =>
          (subEdgeGraph GN S_in).fkExpect (extPartition GN (wiredPartition (Box d N)) S_in ω) p q
            (fun σ => if B_K (bdy (resBoxCfg hTN (spliceCfg S_in σ ω))) ∧ ¬ hasArmInBox (resBoxCfg hTN (spliceCfg S_in σ ω)) x ∧
                GT.connRel freePartition (resBoxCfg hTN (spliceCfg S_in σ ω)) x y then (1 : ℝ) else 0))
      ≤ GN.fkExpect (wiredPartition (Box d N)) p q (fun ω =>
          (subEdgeGraph GN S_in).fkExpect (extPartition GN (wiredPartition (Box d N)) S_in ω) p q
            (fun σ => if B_K (bdy (resBoxCfg hTN (spliceCfg S_in σ ω))) then (1 : ℝ) else 0) *
          GT.fkEventProb freePartition p q (fun ω' => GT.connRel freePartition ω' x y)) := by
        unfold fkExpect; refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (GN.fkProb_nonneg _ hp0.le hp1.le hq0 ω)
        let vEmb : V_T → {w : Site d // w ∈ Box d N} := fun u => ⟨u.1, Box_subset_Box_lat hTN u.2⟩
        let ξ_T : Setoid V_T := Setoid.comap vEmb (extPartition GN (wiredPartition (Box d N)) S_in ω)
        have hend_eqv : ∀ e : {e // e ∈ S_in},
            (GN.src e.1 = vEmb (GT.src (eqv e)) ∧ GN.dst e.1 = vEmb (GT.dst (eqv e))) ∨
            (GN.src e.1 = vEmb (GT.dst (eqv e)) ∧ GN.dst e.1 = vEmb (GT.src (eqv e))) := fun e => by
          left; constructor
          · apply Subtype.ext; exact (congrArg (fun x : {e // e ∈ S_in} => x.1.1.1) (eqv.symm_apply_apply e)).symm
          · apply Subtype.ext; exact (congrArg (fun x : {e // e ∈ S_in} => stepPos x.1.1.1 x.1.1.2) (eqv.symm_apply_apply e)).symm
        have heq_in := subEdgeGraph_ext_fkExpect_eq GN (wiredPartition (Box d N)) GT S_in vEmb
          (fun u v h => Subtype.ext (congrArg (fun x : {w : Site d // w ∈ Box d N} => x.1) h))
          eqv hend_eqv ω (p := p) hq0
          (fun σ => if B_K (bdy σ) ∧ ¬ hasArmInBox σ x ∧ GT.connRel freePartition σ x y then (1 : ℝ) else 0)
        have heq_inB := subEdgeGraph_ext_fkExpect_eq GN (wiredPartition (Box d N)) GT S_in vEmb
          (fun u v h => Subtype.ext (congrArg (fun x : {w : Site d // w ∈ Box d N} => x.1) h))
          eqv hend_eqv ω (p := p) hq0
          (fun σ => if B_K (bdy σ) then (1 : ℝ) else 0)
        have hstep_bdy : ∀ a b : {w : Site d // w ∈ Box d N},
            a.1 ∈ Box d T → b.1 ∉ Box d T →
            (∃ e : {e : LatticeEdge d // e ∈ inducedEdges (Box d N)},
              ((a = GN.src e ∧ b = GN.dst e) ∨ (a = GN.dst e ∧ b = GN.src e))) →
            a.1 ∈ innerBoundary (Box d T) := by
          intro a b ha hb ⟨e, hend⟩
          rw [mem_innerBoundary_Box_iff]; refine ⟨ha, ?_⟩
          by_contra hno; push Not at hno
          apply hb; refine mem_Box_iff.mpr fun j => ?_
          have ha_j := mem_Box_iff.mp ha j; have hno_j := hno j
          rcases hend with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · have hst : b.1 = stepPos a.1 e.1.2 := by
              have h1 := congrArg Subtype.val ha'; have h2 := congrArg Subtype.val hb'
              simp only [GN, regionGraph] at h1 h2; rw [h2, h1]
            rw [hst]; dsimp only [stepPos]; by_cases hj : j = e.1.2
            · subst hj; simp only [Function.update_self]; omega
            · simp only [Function.update_of_ne hj]; exact ha_j
          · have hst : a.1 = stepPos b.1 e.1.2 := by
              have h1 := congrArg Subtype.val ha'; have h2 := congrArg Subtype.val hb'
              simp only [GN, regionGraph] at h1 h2; rw [h1, h2]
            rw [hst] at ha_j hno_j; dsimp only [stepPos] at ha_j hno_j; by_cases hj : j = e.1.2
            · subst hj; simp only [Function.update_self] at ha_j hno_j; omega
            · simp only [Function.update_of_ne hj] at ha_j; exact ha_j
        have hξ_bdy : ∀ u v : V_T, ξ_T.r u v →
            u = v ∨ (u.1 ∈ innerBoundary (Box d T) ∧ v.1 ∈ innerBoundary (Box d T)) := by
          intro u v hr
          have hwalk : ∀ a b : {w : Site d // w ∈ Box d N},
              (extPartition GN (wiredPartition (Box d N)) S_in ω).r a b →
              a = b ∨ ((a.1 ∈ Box d T → a.1 ∈ innerBoundary (Box d T)) ∧ (b.1 ∈ Box d T → b.1 ∈ innerBoundary (Box d T))) := by
            intro a b h; change Relation.EqvGen _ a b at h
            induction h with
            | rel c d' hst =>
              rcases hst with hw | ⟨e, he, hend⟩
              · rcases hw with rfl | ⟨ha, hb⟩
                · exact Or.inl rfl
                · right; constructor <;> intro hmem
                  · rw [mem_innerBoundary_Box_iff] at ha ⊢
                    obtain ⟨_, j, hj⟩ := ha; have hm := mem_Box_iff.mp hmem j
                    exact ⟨hmem, j, by rcases hj with hj | hj <;> [left; right] <;> omega⟩
                  · rw [mem_innerBoundary_Box_iff] at hb ⊢
                    obtain ⟨_, j, hj⟩ := hb; have hm := mem_Box_iff.mp hmem j
                    exact ⟨hmem, j, by rcases hj with hj | hj <;> [left; right] <;> omega⟩
              · have he_out : e ∉ S_in := fun hin => by simp [hin] at he
                by_cases h1 : c.1 ∈ Box d T
                · by_cases h2 : d'.1 ∈ Box d T
                  · exfalso; apply he_out
                    have he_in : e.1 ∈ inducedEdges (Box d T) := by
                      rcases Finset.mem_filter.mp e.2 with ⟨hp, hd⟩
                      rcases Finset.mem_product.mp hp with ⟨_, hs2⟩
                      rcases hend with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
                      · have h1' : e.1.1 = c.1 := congrArg Subtype.val ha'
                        have h2' : stepPos e.1.1 e.1.2 = d'.1 := congrArg Subtype.val hb'
                        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1' ▸ h1, hs2⟩, h2' ▸ h2⟩
                      · have h1' : e.1.1 = d'.1 := congrArg Subtype.val ha'
                        have h2' : stepPos e.1.1 e.1.2 = c.1 := congrArg Subtype.val hb'
                        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1' ▸ h2, hs2⟩, h2' ▸ h1⟩
                    exact Finset.mem_image.mpr ⟨⟨e.1, he_in⟩, Finset.mem_univ _, rfl⟩
                  · exact Or.inr ⟨fun _ => hstep_bdy c d' h1 h2 ⟨e, by
                      rcases hend with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
                      · exact Or.inl ⟨ha'.symm, hb'.symm⟩
                      · exact Or.inr ⟨hb'.symm, ha'.symm⟩⟩, fun h => (h2 h).elim⟩
                · by_cases h2 : d'.1 ∈ Box d T
                  · exact Or.inr ⟨fun h => (h1 h).elim, fun _ => hstep_bdy d' c h2 h1 ⟨e, by
                      rcases hend with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
                      · exact Or.inr ⟨hb'.symm, ha'.symm⟩
                      · exact Or.inl ⟨ha'.symm, hb'.symm⟩⟩⟩
                  · exact Or.inr ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
            | refl _ => exact Or.inl rfl
            | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
            | trans _ _ _ _ _ i1 i2 =>
              rcases i1 with rfl | ⟨h1, h2⟩
              · exact i2
              · rcases i2 with rfl | ⟨_, h3⟩
                · exact Or.inr ⟨h1, h2⟩
                · exact Or.inr ⟨h1, h3⟩
          rcases hwalk _ _ hr with heq | ⟨hu, hv⟩
          · exact Or.inl (Subtype.ext (congrArg (fun x : {w : Site d // w ∈ Box d N} => x.1) heq))
          · exact Or.inr ⟨hu u.2, hv v.2⟩
        have heq_cfg : ∀ σ : Config {e // e ∈ S_in}, resBoxCfg hTN (spliceCfg S_in σ ω) = fun e => σ (eqv.symm e) := fun σ => by
          funext e; dsimp only [resBoxCfg, spliceCfg, eqv]
          have hmem : emb e ∈ S_in := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          rw [dite_eq_left hmem]; rfl
        have hprob_in : (subEdgeGraph GN S_in).fkExpect (extPartition GN (wiredPartition (Box d N)) S_in ω) p q
            (fun σ => if B_K (bdy (resBoxCfg hTN (spliceCfg S_in σ ω))) ∧ ¬ hasArmInBox (resBoxCfg hTN (spliceCfg S_in σ ω)) x ∧
                GT.connRel freePartition (resBoxCfg hTN (spliceCfg S_in σ ω)) x y then (1 : ℝ) else 0) =
            GT.fkEventProb ξ_T p q (fun σ => B_K (bdy σ) ∧ ¬ hasArmInBox σ x ∧ GT.connRel freePartition σ x y) := by
          simp_rw [heq_cfg]; rw [heq_in]
          unfold fkEventProb fkExpect; refine Finset.sum_congr rfl fun σ _ => ?_
          dsimp only; by_cases h : B_K (bdy σ) ∧ ¬ hasArmInBox σ x ∧ GT.connRel freePartition σ x y
          · rw [ite_eq_left h, ite_eq_left h, mul_one]
          · rw [ite_eq_right h, ite_eq_right h, mul_zero]
        have hprob_inB : (subEdgeGraph GN S_in).fkExpect (extPartition GN (wiredPartition (Box d N)) S_in ω) p q
            (fun σ => if B_K (bdy (resBoxCfg hTN (spliceCfg S_in σ ω))) then (1 : ℝ) else 0) =
            GT.fkEventProb ξ_T p q (fun σ => B_K (bdy σ)) := by
          simp_rw [heq_cfg]; rw [heq_inB]
          unfold fkEventProb fkExpect; refine Finset.sum_congr rfl fun σ _ => ?_
          dsimp only; by_cases h : B_K (bdy σ)
          · rw [ite_eq_left h, ite_eq_left h, mul_one]
          · rw [ite_eq_right h, ite_eq_right h, mul_zero]
        exact hprob_in.trans_le ((nonbdy_conn_box_le_free hp0 hp1 hq x y B_K ξ_T hξ_bdy).trans_eq
          (congrArg (fun r => r * GT.fkEventProb freePartition p q (fun ω' => GT.connRel freePartition ω' x y)) hprob_inB.symm))
    _ = GN.fkExpect (wiredPartition (Box d N)) p q (fun ω =>
          (subEdgeGraph GN S_in).fkExpect (extPartition GN (wiredPartition (Box d N)) S_in ω) p q
            (fun σ => if B_K (bdy (resBoxCfg hTN (spliceCfg S_in σ ω))) then (1 : ℝ) else 0)) *
        GT.fkEventProb freePartition p q (fun ω' => GT.connRel freePartition ω' x y) := by
        unfold fkExpect; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring

end Deficits

end FkSlab
