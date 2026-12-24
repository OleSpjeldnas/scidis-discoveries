import WseptFixedMachines.WRK_BLK
import WseptFixedMachines.LowerBridge
import WseptFixedMachines.Assembly
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# End-to-end formalization of the fixed-machine WSEPT exponent

Unconditionally proves in Lean 4.36.0 + Mathlib (`fc4f59e577`) with no proof holes
and no custom postulates:

1. **`upper_equal_ratio`**: for any `m ≥ 2`, `Δ ≥ 0`, `n ≥ 1`, any `I : Instance n` with `I.SCVLe Δ`,
   and any list order `ord : Fin n ≃ Fin n`, instantiates `WseptAssembly.upper_assembly` using
   `WseptFixedMachines.hsb_for_exponent`, `WseptFixedMachines.wrk_for_exponent`, `WseptFixedMachines.blk_start_bound`, and the
   exact moment/tail-integral identities of `WseptFixedMachines.BasicLemmas`:
   `cost(listPolicy ord, I.eqRatio) ≤ (1 + CB m * WseptExponent.CM m (cH m) (cW m) Δ) * OPT(I.eqRatio)`.
2. **`upper_general`**: for any `m ≥ 2`, `Δ ≥ 0`, any `I : Instance n` with `I.SCVLe Δ`, and any
   WSEPT order `ord` (`Antitone (ratio ∘ ord)`), instantiates `WseptAssembly.ratio_reduction` using
   `wsept_cost_eq_prefix_sum` and `OPT_sub_le` (removal monotonicity):
   `cost(listPolicy ord, I) ≤ (1 + CB m * WseptExponent.CM m (cH m) (cW m) Δ) * OPT(I)`.
3. **`main`**: the two-sided theorem with a logarithmic upper-bound factor:
   for all `m ≥ 2` there exist explicit `0 < c_m ≤ C_m` such that for all `Δ ≥ 2^(2m)`:
   - every finite job set with `SCVLe Δ` and any WSEPT order satisfies
     `E[WSEPT] ≤ C_m * Δ^((m-1)/(2m)) * (log(Δ+2))^((m+1)/(2m)) * OPT`, and
   - there exists a finite job set with `SCVLe Δ`, `0 < OPT`, and a WSEPT order satisfying
     `c_m * Δ^((m-1)/(2m)) * OPT ≤ E[WSEPT]`.
4. **Log-free exact exponent**:
   `mass_log_free`, `upper_equal_ratio_log_free`, `upper_general_log_free`, and `main_log_free`
   using the single cutoff `T = √O * (Δ+1)^((m+1)/(2m))`, closing the `(log(Δ+2))^((m+1)/(2m))`
   factor to yield the rate `Θ_m(Δ^((m-1)/(2m)))`.
-/

namespace WseptFixedMachines

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ## Headline upper bound via `WseptAssembly` -/

/-- Equal-ratio upper bound via `WseptAssembly.upper_assembly` with every hypothesis discharged. -/
theorem upper_equal_ratio {m n : ℕ} (hm : 2 ≤ m) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (I : Instance n) (hSCV : I.SCVLe Δ) (ord : Fin n ≃ Fin n) :
    ((staticListPolicy (by omega : 0 < m) ord).cost (by omega : 0 < m) I.eqRatio).toReal ≤
      (1 + CB m * WseptExponent.CM m (cH m) (cW m) Δ) *
        (OPT m n (by omega : 0 < m) I.eqRatio).toReal := by
  have hm0 : 0 < m := by omega
  by_cases hn : n = 0
  · subst hn
    have h0 : ((staticListPolicy hm0 ord).cost hm0 I.eqRatio) = 0 := by simp [Policy.cost]
    rw [h0, ENNReal.toReal_zero, OPT_eq_zero_of_zero_jobs hm0, ENNReal.toReal_zero, mul_zero]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    set O := (OPT m n hm0 I.eqRatio).toReal
    have hO_pos : 0 < O :=
      ENNReal.toReal_pos (OPT_eqRatio_pos hm0 I hpos).ne' (OPT_lt_top hm0 I.eqRatio).ne
    set G := ∑ j : Fin n, I.mean j
    have hG_eq : G = ∫ u in Set.Ioi (0 : ℝ), I.Q u := (integral_Q_eq_sum_mean I).symm
    have hG0 : 0 ≤ G := Finset.sum_nonneg fun j _ => I.mean_nonneg j
    have hES_le : ∀ j : Fin n,
        (∫⁻ x, (staticListPolicy hm0 ord).startTime hm0 x j
          ∂((staticListPolicy hm0 ord).meas I.eqRatio)).toReal ≤ CB m * Real.sqrt O :=
      fun j => blk_start_bound hm I ord j
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    obtain ⟨jmax, _, hjmax⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin n => (∫⁻ x, (staticListPolicy hm0 ord).startTime hm0 x j
        ∂((staticListPolicy hm0 ord).meas I.eqRatio)).toReal) hne
    set ES := (∫⁻ x, (staticListPolicy hm0 ord).startTime hm0 x jmax
      ∂((staticListPolicy hm0 ord).meas I.eqRatio)).toReal
    have hL1 : ((staticListPolicy hm0 ord).cost hm0 I.eqRatio).toReal ≤ O + G * ES := by
      have hcost_fin := listPolicy_cost_lt_top hm0 I.eqRatio ord
      have hsplit : ((staticListPolicy hm0 ord).cost hm0 I.eqRatio).toReal =
          (I.eqRatio.ownE).toReal +
          ∑ j : Fin n, (I.mean j) *
            (∫⁻ x, (staticListPolicy hm0 ord).startTime hm0 x j
              ∂((staticListPolicy hm0 ord).meas I.eqRatio)).toReal := by
        rw [policy_cost_eq_own_add_wait]
        have hown_lt : I.eqRatio.ownE < ⊤ := I.eqRatio.ownE_lt_top
        have hwait_lt : ∑ j : Fin n, (I.eqRatio.w j : ℝ≥0∞) *
            ∫⁻ x, (staticListPolicy hm0 ord).startTime hm0 x j
              ∂((staticListPolicy hm0 ord).meas I.eqRatio) < ⊤ := by
          rw [policy_cost_eq_own_add_wait] at hcost_fin
          exact (ENNReal.add_lt_top.mp hcost_fin).2
        rw [ENNReal.toReal_add hown_lt.ne hwait_lt.ne]
        congr 1
        rw [ENNReal.toReal_sum fun j _ => by
          by_contra htop
          exact hwait_lt.ne (top_le_iff.mp (le_trans (le_of_eq htop.symm)
            (Finset.single_le_sum (f := fun j => (I.eqRatio.w j : ℝ≥0∞) *
              ∫⁻ x, (staticListPolicy hm0 ord).startTime hm0 x j
                ∂((staticListPolicy hm0 ord).meas I.eqRatio))
              (fun _ _ => zero_le) (Finset.mem_univ j))))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ENNReal.toReal_mul, I.eqRatio_w_coe, ← I.ofReal_mean, ENNReal.toReal_ofReal (I.mean_nonneg j)]
      rw [hsplit]
      have hown_le : (I.eqRatio.ownE).toReal ≤ O :=
        ENNReal.toReal_mono (OPT_lt_top hm0 I.eqRatio).ne (l1_own_le_OPT hm0 I.eqRatio)
      have hsum_le : ∑ j : Fin n, I.mean j *
          (∫⁻ x, (staticListPolicy hm0 ord).startTime hm0 x j
            ∂((staticListPolicy hm0 ord).meas I.eqRatio)).toReal ≤ G * ES := by
        calc ∑ j : Fin n, I.mean j * _
            ≤ ∑ j : Fin n, I.mean j * ES :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hjmax j (Finset.mem_univ j)) (I.mean_nonneg j)
          _ = G * ES := by rw [← Finset.sum_mul]
      linarith
    exact WseptAssembly.upper_assembly m hm I.Q O (cH m) (cW m) Δ I.tstar (CB m)
      ((staticListPolicy hm0 ord).cost hm0 I.eqRatio).toReal G ES
      hO_pos (cH_pos hm0) (cW_pos hm0) hΔ (tstar_nonneg I)
      I.Q_nonneg (I.Q_antitone.antitoneOn _) (Q_integrableOn I) (uQ_integrableOn I hSCV)
      (wrk_for_exponent hm I (tstar_nonneg I) (fun u hu0 hult => one_lt_Q_of_lt_tstar I hu0 hult)
        (Q_integrableOn I) (fun j => lintegral_trunc_eq_tailProb I j (tstar_nonneg I)))
      (fun u htu hu => hsb_for_exponent hm I (fun v hv => Q_le_one_of_tstar_le I hv) htu hu)
      (integral_uQ_le_scv I hm0 hΔ hSCV)
      hG_eq (CB_nonneg hm) hL1 (hES_le jmax)

/-- Generic equal-ratio-to-general-weight reduction via `WseptAssembly.ratio_reduction` and removal monotonicity. -/
private lemma upper_general_of_eqRatio {m n : ℕ} (hm0 : 0 < m)
    (I : Instance n) (ord : Fin n ≃ Fin n)
    (hanti : Antitone (fun k => (I.w (ord k) : ℝ) / I.mean (ord k)))
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ)
    (heq : ∀ (t : ℕ) (ht : t ≤ n),
      ((staticListPolicy hm0 (Equiv.refl (Fin t))).cost hm0
        (subInstance I (prefixEmb ord t ht)).eqRatio).toReal ≤
      ρ * (OPT m t hm0 (subInstance I (prefixEmb ord t ht)).eqRatio).toReal) :
    ((staticListPolicy hm0 ord).cost hm0 I).toReal ≤
      ρ * (OPT m n hm0 I).toReal := by
  let r : ℕ → ℝ := fun k => if hk : k < n then (I.w (ord ⟨k, hk⟩) : ℝ) / I.mean (ord ⟨k, hk⟩) else 0
  let d : Fin n → ℝ := fun i => r i.1 - r (i.1 + 1)
  have hd_nn : ∀ i : Fin n, 0 ≤ d i := fun i => by
    dsimp only [d, r]; rw [dif_pos i.2]
    by_cases h1 : i.1 + 1 < n
    · rw [dif_pos h1]
      exact sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (Nat.le_succ i.1)))
    · rw [dif_neg h1, sub_zero]; exact div_nonneg (I.w _).coe_nonneg (I.mean_nonneg _)
  let Lst : Fin n → ℝ := fun i =>
    ((staticListPolicy hm0 (Equiv.refl (Fin (i.1 + 1)))).cost hm0
      (subInstance I (prefixEmb ord (i.1 + 1) (by omega))).eqRatio).toReal
  let V : Fin n → ℝ := fun i =>
    (OPT m (i.1 + 1) hm0 (subInstance I (prefixEmb ord (i.1 + 1) (by omega))).eqRatio).toReal
  have hW_eq : ((staticListPolicy hm0 ord).cost hm0 I).toReal = ∑ i : Fin n, d i * Lst i := by
    rw [wsept_cost_eq_prefix_sum hm0 I ord hanti]
    have hbij : ∑ t ∈ Finset.Icc 1 n,
        ENNReal.ofReal (r (t - 1) - r t) *
          (if ht : t ≤ n then
            (staticListPolicy hm0 (Equiv.refl (Fin t))).cost hm0
              (subInstance I (prefixEmb ord t ht)).eqRatio
          else 0) =
        ∑ i : Fin n, ENNReal.ofReal (d i) *
          (staticListPolicy hm0 (Equiv.refl (Fin (i.1 + 1)))).cost hm0
            (subInstance I (prefixEmb ord (i.1 + 1) (by omega))).eqRatio := by
      refine Finset.sum_bij (fun t ht => ⟨t - 1, by simp only [Finset.mem_Icc] at ht; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          simp only [Finset.mem_Icc] at ha hb
          have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (fun i _ => ⟨i.1 + 1, by simp only [Finset.mem_Icc]; omega, Fin.ext (by simp)⟩)
        (fun t ht => by
          simp only [Finset.mem_Icc] at ht
          rw [dif_pos ht.2]
          dsimp only [d]
          have hsub : t - 1 + 1 = t := by omega
          have hcongr : ∀ (t₁ t₂ : ℕ) (h1 : t₁ ≤ n) (h2 : t₂ ≤ n), t₁ = t₂ →
              (staticListPolicy hm0 (Equiv.refl (Fin t₁))).cost hm0
                (subInstance I (prefixEmb ord t₁ h1)).eqRatio =
              (staticListPolicy hm0 (Equiv.refl (Fin t₂))).cost hm0
                (subInstance I (prefixEmb ord t₂ h2)).eqRatio := by
            rintro _ _ _ _ rfl; rfl
          exact congrArg₂ (· * ·)
            (congrArg (fun z => ENNReal.ofReal (r (t - 1) - r z)) hsub.symm)
            (hcongr t (t - 1 + 1) ht.2 (by omega) hsub.symm))
    rw [hbij, ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (listPolicy_cost_lt_top hm0 _ _).ne]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hd_nn i)]
  have hOPT_ge : ∑ i : Fin n, d i * V i ≤ (OPT m n hm0 I).toReal := by
    have hsum_e : ∑ i : Fin n, ENNReal.ofReal (d i) *
        OPT m (i.1 + 1) hm0 (subInstance I (prefixEmb ord (i.1 + 1) (by omega))).eqRatio ≤
        OPT m n hm0 I := by
      refine le_iInf fun π => ?_
      have hterm : ∀ i : Fin n,
          ENNReal.ofReal (d i) *
            OPT m (i.1 + 1) hm0 (subInstance I (prefixEmb ord (i.1 + 1) (by omega))).eqRatio ≤
          ENNReal.ofReal (d i) *
            ∑ k : Fin (i.1 + 1), (I.meanE (ord ⟨k.1, by omega⟩)) *
              ∫⁻ x, π.completionTime hm0 x (ord ⟨k.1, by omega⟩) ∂(π.meas I) := fun i => by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        let emb := prefixEmb ord (i.1 + 1) (by omega)
        calc OPT m (i.1 + 1) hm0 (subInstance I emb).eqRatio
            ≤ (liftPolicy hm0 I emb π).cost hm0 (subInstance I emb).eqRatio := iInf_le _ _
          _ = ∑ k : Fin (i.1 + 1), (I.meanE (emb k)) *
                ∫⁻ x, π.completionTime hm0 x (emb k) ∂(π.meas I) := by
              unfold Policy.cost Policy.meas liftPolicy
              refine (lintegral_finset_sum_enn Finset.univ
                (f := fun k x => (((subInstance I emb).eqRatio.w k) : ℝ≥0∞) *
                  (Policy.completionTime hm0 (liftPolicy hm0 I emb π) x k))
                (fun k _ => measurable_const.mul ((liftPolicy hm0 I emb π).measurable_completionTime hm0 k))).trans ?_
              refine Finset.sum_congr rfl fun k _ => ?_
              refine (lintegral_const_mul (((subInstance I emb).eqRatio.w k) : ℝ≥0∞)
                ((liftPolicy hm0 I emb π).measurable_completionTime hm0 k)).trans ?_
              have hw : (((subInstance I emb).eqRatio.w k) : ℝ≥0∞) = I.meanE (emb k) := by
                rw [Instance.eqRatio_w_coe]; rfl
              rw [hw]; congr 1
              refine (lintegral_congr fun x : (π.Ξ × (Fin n → ℝ≥0)) × (Fin (i.1 + 1) → ℝ≥0) =>
                liftPolicy_completionTime_eq hm0 I emb π x.1.1 x.1.2 x.2 k).trans ?_
              have hmp : MeasurePreserving
                  (fun q : (π.Ξ × (Fin n → ℝ≥0)) × (Fin (i.1 + 1) → ℝ≥0) => (q.1.1, combineP emb q.1.2 q.2))
                  ((π.ν.prod I.P).prod (subInstance I emb).P) (π.ν.prod I.P) :=
                ((MeasurePreserving.id π.ν).prod ⟨measurable_combineP emb, map_combineP_eq I emb⟩).comp
                  (MeasureTheory.measurePreserving_prodAssoc π.ν I.P (subInstance I emb).P)
              exact hmp.lintegral_comp (π.measurable_completionTime hm0 (emb k))
      calc ∑ i : Fin n, ENNReal.ofReal (d i) * _
          ≤ ∑ i : Fin n, ENNReal.ofReal (d i) *
              ∑ k : Fin (i.1 + 1), I.meanE (ord ⟨k.1, by omega⟩) *
                ∫⁻ x, π.completionTime hm0 x (ord ⟨k.1, by omega⟩) ∂(π.meas I) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = ∑ k : Fin n, (I.w (ord k) : ℝ≥0∞) *
              ∫⁻ x, π.completionTime hm0 x (ord k) ∂(π.meas I) := by
            have htel : ∀ k : Fin n, (r k.1 : ℝ) = ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.1 ≤ i.1), d i := by
              intro k
              have haux : ∀ (a b : ℕ), a ≤ b →
                  ∑ t ∈ Finset.Icc a b, (r t - r (t + 1)) = r a - r (b + 1) := by
                intro a b hab; induction b with
                | zero => have : a = 0 := by omega
                          subst this; rw [Finset.Icc_self, Finset.sum_singleton]
                | succ b ih =>
                  by_cases h : a ≤ b
                  · rw [show Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) by
                        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                      Finset.sum_insert (by simp), ih h]; ring
                  · have : a = b + 1 := by omega
                    subst this; rw [Finset.Icc_self, Finset.sum_singleton]
              have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.1 ≤ i.1), d i =
                  ∑ t ∈ Finset.Icc k.1 (n - 1), (r t - r (t + 1)) :=
                Finset.sum_bij (fun i _ => i.1)
                  (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [Finset.mem_Icc]; omega)
                  (fun _ _ _ _ h => Fin.ext h)
                  (fun t ht => by
                    simp only [Finset.mem_Icc] at ht
                    exact ⟨⟨t, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ht.1, rfl⟩)
                  (fun _ _ => rfl)
              have hn1 : 1 ≤ n := by have := k.2; omega
              rw [h1, haux k.1 (n - 1) (by omega), show n - 1 + 1 = n by omega,
                show r n = 0 by simp [r], sub_zero]
            have hswap :
                ∑ i : Fin n, ENNReal.ofReal (d i) *
                  ∑ k : Fin (i.1 + 1), I.meanE (ord ⟨k.1, by omega⟩) *
                    ∫⁻ x, π.completionTime hm0 x (ord ⟨k.1, by omega⟩) ∂(π.meas I) =
                ∑ k : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin n => k.1 ≤ i.1), ENNReal.ofReal (d i)) *
                  (I.meanE (ord k) * ∫⁻ x, π.completionTime hm0 x (ord k) ∂(π.meas I)) := by
              calc _ = ∑ i : Fin n, ∑ k : Fin n,
                    if k.1 ≤ i.1 then ENNReal.ofReal (d i) *
                      (I.meanE (ord k) * ∫⁻ x, π.completionTime hm0 x (ord k) ∂(π.meas I)) else 0 := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.mul_sum, ← Finset.sum_filter]
                    exact Finset.sum_bij (fun k _ => (⟨k.1, by omega⟩ : Fin n))
                      (fun k _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.le_of_lt_succ k.2)
                      (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
                      (fun k hk => by
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                        exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                      (fun _ _ => rfl)
                _ = ∑ k : Fin n, ∑ i : Fin n, _ := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_filter, Finset.sum_mul]
            rw [hswap]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hd_nn i, ← htel k, ← mul_assoc]; congr 1
            dsimp only [r]; rw [dif_pos k.2]
            have hμpos : 0 < I.mean (ord k) := ENNReal.toReal_pos (I.mean_pos _).ne' (I.mean_lt_top _).ne
            rw [← I.ofReal_mean (ord k), ← ENNReal.ofReal_mul (div_nonneg (I.w _).coe_nonneg hμpos.le),
              div_mul_cancel₀ _ hμpos.ne', ENNReal.ofReal_coe_nnreal]
        _ = π.cost hm0 I := by
            unfold Policy.cost
            rw [lintegral_finset_sum_enn Finset.univ (f := fun j x => (I.w j : ℝ≥0∞) * π.completionTime hm0 x j)
              (fun j _ => measurable_const.mul (π.measurable_completionTime hm0 j))]
            have hmul : ∀ j : Fin n, ∫⁻ x, (I.w j : ℝ≥0∞) * π.completionTime hm0 x j ∂(π.meas I) =
                (I.w j : ℝ≥0∞) * ∫⁻ x, π.completionTime hm0 x j ∂(π.meas I) := fun j =>
              lintegral_const_mul _ (π.measurable_completionTime hm0 j)
            simp_rw [hmul]
            exact Equiv.sum_comp ord fun j => (I.w j : ℝ≥0∞) * ∫⁻ x, π.completionTime hm0 x j ∂(π.meas I)
    have hto := ENNReal.toReal_mono (OPT_lt_top hm0 I).ne hsum_e
    rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (OPT_lt_top hm0 _).ne] at hto
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hd_nn _)] using hto
  exact WseptAssembly.ratio_reduction n d Lst V ((staticListPolicy hm0 ord).cost hm0 I).toReal
    (OPT m n hm0 I).toReal ρ hd_nn hW_eq hOPT_ge hρ_nn (fun i => heq (i.1 + 1) (by omega))

/-- General weighted upper bound via `WseptAssembly.ratio_reduction` and removal monotonicity (`OPT_sub_le`). -/
theorem upper_general {m n : ℕ} (hm : 2 ≤ m) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (I : Instance n) (hSCV : I.SCVLe Δ) (ord : Fin n ≃ Fin n)
    (hanti : Antitone (fun k => (I.w (ord k) : ℝ) / I.mean (ord k))) :
    ((staticListPolicy (by omega : 0 < m) ord).cost (by omega : 0 < m) I).toReal ≤
      (1 + CB m * WseptExponent.CM m (cH m) (cW m) Δ) *
        (OPT m n (by omega : 0 < m) I).toReal := by
  have hm0 : 0 < m := by omega
  have hρ_nn : 0 ≤ 1 + CB m * WseptExponent.CM m (cH m) (cW m) Δ := by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 := CB_nonneg hm
    have h2 : 0 ≤ WseptExponent.CM m (cH m) (cW m) Δ := by
      unfold WseptExponent.CM WseptExponent.constA WseptExponent.constB
      have := cH_pos hm0; have := cW_pos hm0
      have hlog : 0 ≤ Real.log (Δ + 2) := Real.log_nonneg (by linarith)
      have hth : 0 ≤ WseptExponent.theta m := by
        unfold WseptExponent.theta
        exact div_nonneg (by linarith) (by positivity)
      have h1th : 0 ≤ 1 - WseptExponent.theta m := by
        unfold WseptExponent.theta; rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have hden : 0 < 1 - 2 / ((m : ℝ) + 1) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
      have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hAnn : 0 ≤ 1 / Real.sqrt (cW m) + (cH m) ^ (-(1 / ((m : ℝ) + 1))) / (1 - 2 / ((m : ℝ) + 1)) + 1 / 2 := by
        positivity
      have hBnn : 0 ≤ 3 / 2 * (cH m) ^ (-(1 / (2 * (m : ℝ)))) := by positivity
      exact add_nonneg hAnn (mul_nonneg (mul_nonneg hBnn (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg hlog _))
    linarith [mul_nonneg h1 h2]
  exact upper_general_of_eqRatio hm0 I ord hanti hρ_nn fun t ht =>
    upper_equal_ratio hm hΔ (subInstance I (prefixEmb ord t ht))
      (subInstance_SCVLe I _ hSCV) (Equiv.refl _)

/-! ## Log-free upper bound `O_m(Δ^((m-1)/(2m)))` -/

/-- Single-cutoff mass bound removing the `(log(Δ+2))^((m+1)/(2m))` factor completely!
Uses cutoff `T = √O * (Δ + 1)^((m+1)/(2m))` on `[0, t*]`, `(t*, max t* T]`, and `(max t* T, ∞)`. -/
lemma mass_log_free (m : ℕ) (hm : 2 ≤ m) (Q : ℝ → ℝ) (O cH cW Δ tstar : ℝ)
    (hO : 0 < O) (hcH : 0 < cH) (hcW : 0 < cW) (hΔ : 0 ≤ Δ) (ht : 0 ≤ tstar)
    (hQnn : ∀ u, 0 ≤ Q u) (hQanti : AntitoneOn Q (Set.Ioi 0))
    (hQint : IntegrableOn Q (Set.Ioi 0))
    (huQint : IntegrableOn (fun u => u * Q u) (Set.Ioi 0))
    (hWRK : ∫ u in (0 : ℝ)..tstar, Q u ≤ Real.sqrt (O / cW))
    (hHSB : ∀ u, tstar ≤ u → 0 < u → cH * u ^ 2 * Q u ^ (m + 1) ≤ O)
    (hmom : ∫ u in Set.Ioi 0, u * Q u ≤ (Δ + 1) * O / 2) :
    ∫ u in Set.Ioi 0, Q u ≤
      (1 / Real.sqrt cW +
        (((m : ℝ) + 1) / ((m : ℝ) - 1)) * cH ^ (-(1 / ((m : ℝ) + 1))) + 1 / 2) *
        (Δ + 1) ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) * Real.sqrt O := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set D := Δ + 1
  have hD1 : 1 ≤ D := by linarith
  have hDpos : 0 < D := by linarith
  set s := Real.sqrt O
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hO
  set p : ℝ := 2 / ((m : ℝ) + 1)
  set θ : ℝ := ((m : ℝ) - 1) / (2 * (m : ℝ))
  have hp_pos : 0 < p := by positivity
  have hp_lt1 : p < 1 := by change 2 / ((m : ℝ) + 1) < 1; rw [div_lt_one (by positivity)]; linarith
  have h1p_eq : 1 - p = ((m : ℝ) - 1) / ((m : ℝ) + 1) := by
    change 1 - 2 / ((m : ℝ) + 1) = _; field_simp; ring
  have h1p_pos : 0 < 1 - p := by linarith
  have hθ_nn : 0 ≤ θ := div_nonneg (by linarith) (by positivity)
  set T := s * D ^ (((m : ℝ) + 1) / (2 * (m : ℝ)))
  have hT_pos : 0 < T := mul_pos hs_pos (Real.rpow_pos_of_pos hDpos _)
  set M := max tstar T
  have hM_ge_t : tstar ≤ M := le_max_left _ _
  have hM_ge_T : T ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le hT_pos hM_ge_T
  -- Split `(0, ∞) = (0, t*] ∪ (t*, M] ∪ (M, ∞)`
  have hsplit : ∫ u in Set.Ioi (0 : ℝ), Q u =
      (∫ u in Set.Ioc 0 tstar, Q u) +
      (∫ u in Set.Ioc tstar M, Q u) +
      (∫ u in Set.Ioi M, Q u) := by
    have h1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 M ∪ Set.Ioi M := (Set.Ioc_union_Ioi_eq_Ioi hM_pos.le).symm
    have h2 : Set.Ioc (0 : ℝ) M = Set.Ioc 0 tstar ∪ Set.Ioc tstar M :=
      (Set.Ioc_union_Ioc_eq_Ioc ht hM_ge_t).symm
    rw [h1, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hQint.mono_set Ioc_subset_Ioi_self) (hQint.mono_set (Set.Ioi_subset_Ioi hM_pos.le)),
      h2, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hQint.mono_set Ioc_subset_Ioi_self) (hQint.mono_set fun u hu => lt_of_le_of_lt ht hu.1)]
  -- Part 1: `(0, t*]`
  have hI1 : ∫ u in Set.Ioc 0 tstar, Q u ≤ (1 / Real.sqrt cW) * s := by
    rw [← intervalIntegral.integral_of_le ht]
    refine le_trans hWRK ?_
    rw [Real.sqrt_div hO.le, one_div_mul_eq_div]
  -- Part 2: `(t*, M]` via HSB: `Q(u) ≤ cH^{-1/(m+1)} * s^p * u^{-p}`
  have hI2 : ∫ u in Set.Ioc tstar M, Q u ≤
      (((m : ℝ) + 1) / ((m : ℝ) - 1)) * cH ^ (-(1 / ((m : ℝ) + 1))) * D ^ θ * s := by
    by_cases htm : tstar = M
    · rw [htm, Set.Ioc_self, setIntegral_empty]
      have : 0 < (m : ℝ) - 1 := by linarith
      positivity
    · have hlt : tstar < M := lt_of_le_of_ne hM_ge_t htm
      have hM_eq_T : M = T := (max_eq_right_iff.mpr (by
        by_contra h; push Not at h; exact htm (max_eq_left h.le).symm))
      rw [hM_eq_T]
      have hpt : ∀ u ∈ Set.Ioc tstar T,
          Q u ≤ cH ^ (-(1 / ((m : ℝ) + 1))) * s ^ p * u ^ (-p) := fun u hu => by
        have hu0 : 0 < u := lt_of_le_of_lt ht hu.1
        have hH := hHSB u hu.1.le hu0
        have hpow : Q u ^ (m + 1) ≤ O / cH * u ^ (-2 : ℝ) := by
          rw [show u ^ (-2 : ℝ) = (u ^ 2)⁻¹ by rw [Real.rpow_neg hu0.le]; norm_cast]
          have : cH * u ^ 2 * Q u ^ (m + 1) ≤ O := hH
          rw [show O / cH * (u ^ 2)⁻¹ = O / (cH * u ^ 2) by field_simp, le_div_iff₀ (by positivity)]
          linarith
        have hraise := Real.rpow_le_rpow (pow_nonneg (hQnn u) _) hpow (show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity)
        have hlhs : (Q u ^ (m + 1)) ^ (1 / ((m : ℝ) + 1)) = Q u := by
          rw [← Real.rpow_natCast (Q u) (m + 1), ← Real.rpow_mul (hQnn u)]
          push_cast; rw [mul_one_div_cancel (by positivity), Real.rpow_one]
        have hrhs : (O / cH * u ^ (-2 : ℝ)) ^ (1 / ((m : ℝ) + 1)) =
            cH ^ (-(1 / ((m : ℝ) + 1))) * s ^ p * u ^ (-p) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hu0.le _),
            Real.div_rpow hO.le hcH.le, ← Real.rpow_mul hu0.le,
            show (-2 : ℝ) * (1 / ((m : ℝ) + 1)) = -p by change _ = -(2 / _); ring,
            show O = s ^ 2 from (Real.sq_sqrt hO.le).symm,
            ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le,
            show (2 : ℕ) * (1 / ((m : ℝ) + 1)) = p by change _ = 2 / _; push_cast; ring,
            div_eq_mul_inv, ← Real.rpow_neg hcH.le]
          ring
        rwa [hlhs, hrhs] at hraise
      have hint_dom : IntegrableOn (fun u : ℝ => u ^ (-p)) (Set.Ioc tstar T) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (lt_of_le_of_lt ht (hM_eq_T ▸ hlt)).le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set
          fun u hu => ⟨lt_of_le_of_lt ht hu.1, hu.2⟩
      have hint_Q : IntegrableOn Q (Set.Ioc tstar T) := hQint.mono_set fun u hu => lt_of_le_of_lt ht hu.1
      calc ∫ u in Set.Ioc tstar T, Q u
          ≤ ∫ u in Set.Ioc tstar T, cH ^ (-(1 / ((m : ℝ) + 1))) * s ^ p * u ^ (-p) :=
            setIntegral_mono_on hint_Q (hint_dom.const_mul _) measurableSet_Ioc hpt
        _ = cH ^ (-(1 / ((m : ℝ) + 1))) * s ^ p * ∫ u in tstar..T, u ^ (-p) := by
            rw [integral_const_mul, intervalIntegral.integral_of_le (hM_eq_T ▸ hlt).le]
        _ ≤ cH ^ (-(1 / ((m : ℝ) + 1))) * s ^ p * (T ^ (1 - p) / (1 - p)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [integral_rpow (Or.inl (by linarith))]
            rw [show -p + 1 = 1 - p by ring, sub_div]
            linarith [div_nonneg (Real.rpow_nonneg ht (1 - p)) h1p_pos.le]
        _ = (((m : ℝ) + 1) / ((m : ℝ) - 1)) * cH ^ (-(1 / ((m : ℝ) + 1))) * D ^ θ * s := by
            have hTpow : s ^ p * T ^ (1 - p) = D ^ θ * s := by
              have hTdef : T = s * D ^ (((m : ℝ) + 1) / (2 * (m : ℝ))) := rfl
              rw [hTdef, Real.mul_rpow hs_pos.le (Real.rpow_nonneg hDpos.le _),
                ← Real.rpow_mul hDpos.le,
                show ((m : ℝ) + 1) / (2 * (m : ℝ)) * (1 - p) = θ by
                  rw [h1p_eq]; change _ = ((m : ℝ) - 1) / (2 * (m : ℝ)); field_simp]
              calc s ^ p * (s ^ (1 - p) * D ^ θ)
                  = (s ^ p * s ^ (1 - p)) * D ^ θ := by ring
                _ = s * D ^ θ := by rw [← Real.rpow_add hs_pos, show p + (1 - p) = 1 by ring, Real.rpow_one]
                _ = D ^ θ * s := mul_comm _ _
            have hinv : 1 / (1 - p) = ((m : ℝ) + 1) / ((m : ℝ) - 1) := by
              rw [h1p_eq, one_div_div]
            rw [mul_div_assoc', mul_assoc, hTpow, ← hinv]; ring
  -- Part 3: `(M, ∞)` via second moment: `Q(u) ≤ (u * Q(u)) / T`
  have hI3 : ∫ u in Set.Ioi M, Q u ≤ (1 / 2) * D ^ θ * s := by
    calc ∫ u in Set.Ioi M, Q u
        ≤ ∫ u in Set.Ioi M, (1 / T) * (u * Q u) :=
          setIntegral_mono_on (hQint.mono_set fun u hu => lt_trans hM_pos hu)
            ((huQint.mono_set fun u hu => lt_trans hM_pos hu).const_mul _) measurableSet_Ioi
            fun u hu => by
              have hTu : T ≤ u := le_trans hM_ge_T hu.le
              have : Q u = (1 / u) * (u * Q u) := by field_simp [(lt_trans hM_pos hu).ne']
              conv_lhs => rw [this]
              exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hT_pos hTu)
                (mul_nonneg (lt_trans hM_pos hu).le (hQnn u))
      _ = (1 / T) * ∫ u in Set.Ioi M, u * Q u := integral_const_mul _ _
      _ ≤ (1 / T) * ∫ u in Set.Ioi (0 : ℝ), u * Q u :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set huQint (ae_restrict_of_forall_mem measurableSet_Ioi
              fun u hu => mul_nonneg hu.le (hQnn u))
              (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hM_pos.le)))
            (by positivity)
      _ ≤ (1 / T) * (D * O / 2) := mul_le_mul_of_nonneg_left hmom (by positivity)
      _ = (1 / 2) * D ^ θ * s := by
          have hOeq : O = s * s := (Real.mul_self_sqrt hO.le).symm
          have hDsplit : D / D ^ (((m : ℝ) + 1) / (2 * (m : ℝ))) = D ^ θ := by
            conv_lhs => rw [show D / D ^ (((m : ℝ) + 1) / (2 * (m : ℝ))) =
              D ^ (1 : ℝ) / D ^ (((m : ℝ) + 1) / (2 * (m : ℝ))) by rw [Real.rpow_one]]
            rw [← Real.rpow_sub hDpos]
            congr 1; change 1 - ((m : ℝ) + 1) / (2 * (m : ℝ)) = ((m : ℝ) - 1) / (2 * (m : ℝ))
            field_simp; ring
          rw [hOeq]; change (1 / (s * D ^ (((m : ℝ) + 1) / (2 * (m : ℝ))))) * (D * (s * s) / 2) = _
          calc (1 / (s * D ^ (((m : ℝ) + 1) / (2 * (m : ℝ))))) * (D * (s * s) / 2)
              = (1 / 2) * (D / D ^ (((m : ℝ) + 1) / (2 * (m : ℝ)))) * s := by
                field_simp [hs_pos.ne', (Real.rpow_pos_of_pos hDpos _).ne']
            _ = (1 / 2) * D ^ θ * s := by rw [hDsplit]
  rw [hsplit]
  have hDθ_ge1 : 1 ≤ D ^ θ := Real.one_le_rpow hD1 hθ_nn
  have h1' : (1 / Real.sqrt cW) * s ≤ (1 / Real.sqrt cW) * D ^ θ * s := by
    calc (1 / Real.sqrt cW) * s = (1 / Real.sqrt cW) * 1 * s := by ring
      _ ≤ (1 / Real.sqrt cW) * D ^ θ * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDθ_ge1 (by positivity)) hs_pos.le
  linarith

/-- Explicit log-free upper-bound constant `C_m^{LF}` (independent of `Δ` and `n`). -/
noncomputable def CUpperLF (m : ℕ) : ℝ :=
  1 + CB m * (1 / Real.sqrt (cW m) +
    (((m : ℝ) + 1) / ((m : ℝ) - 1)) * (cH m) ^ (-(1 / ((m : ℝ) + 1))) + 1 / 2)

lemma CUpperLF_pos {m : ℕ} (hm : 2 ≤ m) : 0 < CUpperLF m := by
  unfold CUpperLF
  have hm0 : 0 < m := by omega
  have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have := CB_nonneg hm; have := cW_pos hm0; have := cH_pos hm0
  positivity

/-- Log-free equal-ratio upper bound: `WSEPT ≤ C_m^{LF} * (Δ+1)^((m-1)/(2m)) * OPT`! -/
theorem upper_equal_ratio_log_free {m n : ℕ} (hm : 2 ≤ m) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (I : Instance n) (hSCV : I.SCVLe Δ) (ord : Fin n ≃ Fin n) :
    ((staticListPolicy (by omega : 0 < m) ord).cost (by omega : 0 < m) I.eqRatio).toReal ≤
      CUpperLF m * (Δ + 1) ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) *
        (OPT m n (by omega : 0 < m) I.eqRatio).toReal := by
  have hm0 : 0 < m := by omega
  by_cases hn : n = 0
  · subst hn
    have h0 : (staticListPolicy hm0 ord).cost hm0 I.eqRatio = 0 := by simp [Policy.cost]
    rw [h0, ENNReal.toReal_zero, OPT_eq_zero_of_zero_jobs hm0, ENNReal.toReal_zero, mul_zero]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    set O := (OPT m n hm0 I.eqRatio).toReal
    have hO_pos : 0 < O :=
      ENNReal.toReal_pos (OPT_eqRatio_pos hm0 I hpos).ne' (OPT_lt_top hm0 I.eqRatio).ne
    set G := ∑ j : Fin n, I.mean j
    have hG_mass := mass_log_free m hm I.Q O (cH m) (cW m) Δ I.tstar
      hO_pos (cH_pos hm0) (cW_pos hm0) hΔ (tstar_nonneg I)
      I.Q_nonneg (I.Q_antitone.antitoneOn _) (Q_integrableOn I) (uQ_integrableOn I hSCV)
      (wrk_for_exponent hm I (tstar_nonneg I) (fun u hu0 hult => one_lt_Q_of_lt_tstar I hu0 hult)
        (Q_integrableOn I) (fun j => lintegral_trunc_eq_tailProb I j (tstar_nonneg I)))
      (fun u htu hu => hsb_for_exponent hm I (fun v hv => Q_le_one_of_tstar_le I hv) htu hu)
      (integral_uQ_le_scv I hm0 hΔ hSCV)
    rw [integral_Q_eq_sum_mean] at hG_mass
    have hG0 : 0 ≤ G := Finset.sum_nonneg fun j _ => I.mean_nonneg j
    have hDθ_ge1 : 1 ≤ (Δ + 1) ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) :=
      Real.one_le_rpow (by linarith) (by
        have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        exact div_nonneg (by linarith) (by positivity))
    have hcost_fin := listPolicy_cost_lt_top hm0 I.eqRatio ord
    have hwait_le : ∑ j : Fin n, I.mean j *
        (∫⁻ x, (staticListPolicy hm0 ord).startTime hm0 x j
          ∂((staticListPolicy hm0 ord).meas I.eqRatio)).toReal ≤ G * (CB m * Real.sqrt O) := by
      calc ∑ j : Fin n, I.mean j * _
          ≤ ∑ j : Fin n, I.mean j * (CB m * Real.sqrt O) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (blk_start_bound hm I ord j) (I.mean_nonneg j)
        _ = G * (CB m * Real.sqrt O) := by rw [← Finset.sum_mul]
    have hsplit : ((staticListPolicy hm0 ord).cost hm0 I.eqRatio).toReal =
        (I.eqRatio.ownE).toReal +
        ∑ j : Fin n, I.mean j *
          (∫⁻ x, (staticListPolicy hm0 ord).startTime hm0 x j
            ∂((staticListPolicy hm0 ord).meas I.eqRatio)).toReal := by
      rw [policy_cost_eq_own_add_wait]
      have hwait_lt : ∑ j : Fin n, (I.eqRatio.w j : ℝ≥0∞) *
          ∫⁻ x, (staticListPolicy hm0 ord).startTime hm0 x j
            ∂((staticListPolicy hm0 ord).meas I.eqRatio) < ⊤ := by
        rw [policy_cost_eq_own_add_wait] at hcost_fin
        exact (ENNReal.add_lt_top.mp hcost_fin).2
      rw [ENNReal.toReal_add I.eqRatio.ownE_lt_top.ne hwait_lt.ne]; congr 1
      rw [ENNReal.toReal_sum fun j _ => by
        by_contra htop
        exact hwait_lt.ne (top_le_iff.mp (le_trans (le_of_eq htop.symm)
          (Finset.single_le_sum (f := fun j => (I.eqRatio.w j : ℝ≥0∞) *
            ∫⁻ x, (staticListPolicy hm0 ord).startTime hm0 x j
              ∂((staticListPolicy hm0 ord).meas I.eqRatio))
            (fun _ _ => zero_le) (Finset.mem_univ j))))]
      exact Finset.sum_congr rfl fun j _ => by
        rw [ENNReal.toReal_mul, I.eqRatio_w_coe, ← I.ofReal_mean, ENNReal.toReal_ofReal (I.mean_nonneg j)]
    have hown_le : (I.eqRatio.ownE).toReal ≤ O :=
      ENNReal.toReal_mono (OPT_lt_top hm0 I.eqRatio).ne (l1_own_le_OPT hm0 I.eqRatio)
    rw [hsplit]
    set K := 1 / Real.sqrt (cW m) +
      (((m : ℝ) + 1) / ((m : ℝ) - 1)) * (cH m) ^ (-(1 / ((m : ℝ) + 1))) + 1 / 2
    set Dθ := (Δ + 1) ^ (((m : ℝ) - 1) / (2 * (m : ℝ)))
    have hprod := mul_le_mul_of_nonneg_right hG_mass (mul_nonneg (CB_nonneg hm) (Real.sqrt_nonneg O))
    have hsq : Real.sqrt O * Real.sqrt O = O := Real.mul_self_sqrt hO_pos.le
    calc (I.eqRatio.ownE).toReal + ∑ j : Fin n, I.mean j *
            (∫⁻ x, (staticListPolicy hm0 ord).startTime hm0 x j
              ∂((staticListPolicy hm0 ord).meas I.eqRatio)).toReal
        ≤ O + G * (CB m * Real.sqrt O) := add_le_add hown_le hwait_le
      _ ≤ O + (K * Dθ * Real.sqrt O) * (CB m * Real.sqrt O) := add_le_add le_rfl hprod
      _ = O + CB m * K * Dθ * (Real.sqrt O * Real.sqrt O) := by ring
      _ = O + CB m * K * Dθ * O := by rw [hsq]
      _ ≤ Dθ * O + CB m * K * Dθ * O :=
          add_le_add (le_mul_of_one_le_left hO_pos.le hDθ_ge1) le_rfl
      _ = CUpperLF m * Dθ * O := by unfold CUpperLF; ring

/-! ## Headline two-sided theorems (`main` and `main_log_free`) -/

/-- Explicit upper-bound constant `C_m` for the `WseptAssembly` headline bound
`E[WSEPT] ≤ C_m * Δ^((m-1)/(2m)) * (log(Δ+2))^((m+1)/(2m)) * OPT` on `Δ ≥ 2^(2m)`. -/
noncomputable def CUpper (m : ℕ) : ℝ :=
  1 + CB m * (WseptExponent.constA m (cH m) (cW m) +
    2 * WseptExponent.constB m (cH m))

/-- **Two-sided theorem with a logarithmic upper-bound factor**:
for every fixed `m ≥ 2`, there exist explicit positive constants `0 < c_m ≤ C_m` such that for
every real `Δ ≥ 2^(2m)`:
1. (Upper bound) Every finite instance with `SCVLe Δ` and every WSEPT order satisfies
   `E[WSEPT] ≤ C_m * Δ^((m-1)/(2m)) * (log(Δ+2))^((m+1)/(2m)) * OPT`.
2. (Lower bound) There exists a finite instance with `SCVLe Δ`, `0 < OPT`, and a WSEPT order
   satisfying `c_m * Δ^((m-1)/(2m)) * OPT ≤ E[WSEPT]`. -/
theorem main (m : ℕ) (hm : 2 ≤ m) :
    ∃ (c_m C_m : ℝ), 0 < c_m ∧ c_m ≤ C_m ∧
      ∀ {Δ : ℝ}, (2 : ℝ) ^ (2 * m) ≤ Δ →
        (∀ (n : ℕ) (I : Instance n) (ord : Fin n ≃ Fin n),
          I.SCVLe Δ →
          Antitone (fun k => (I.w (ord k) : ℝ) / I.mean (ord k)) →
          ((staticListPolicy (by omega : 0 < m) ord).cost (by omega : 0 < m) I).toReal ≤
            C_m * Δ ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) *
              (Real.log (Δ + 2)) ^ (1 - ((m : ℝ) - 1) / (2 * (m : ℝ))) *
              (OPT m n (by omega : 0 < m) I).toReal) ∧
        (∃ (n : ℕ) (I : Instance n) (ord : Fin n ≃ Fin n),
          I.SCVLe Δ ∧
          Antitone (fun k => (I.w (ord k) : ℝ) / I.mean (ord k)) ∧
          0 < (OPT m n (by omega : 0 < m) I).toReal ∧
          c_m * Δ ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) *
            (OPT m n (by omega : 0 < m) I).toReal ≤
            ((staticListPolicy (by omega : 0 < m) ord).cost (by omega : 0 < m) I).toReal) := by
  have hm0 : 0 < m := by omega
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine ⟨cLower m, max (cLower m) (CUpper m), cLower_pos m, le_max_left _ _, fun {Δ} hΔ => ?_⟩
  have hΔ1 : 1 ≤ Δ := by
    have : (16 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 4 ≤ 2 * m)
      norm_num at this; exact this
    linarith
  have hΔ0 : 0 ≤ Δ := by linarith
  have hlog1 : 1 ≤ Real.log (Δ + 2) := by
    have h4 : Real.exp 1 ≤ Δ + 2 := by
      have := Real.exp_one_lt_three; linarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr h4
  set θ := ((m : ℝ) - 1) / (2 * (m : ℝ))
  have hθ_eq : WseptExponent.theta m = θ := rfl
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by positivity)
  have h1θ0 : 0 ≤ 1 - θ := by
    change 0 ≤ 1 - ((m : ℝ) - 1) / (2 * (m : ℝ))
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hDθ_le : (Δ + 1) ^ θ ≤ 2 * Δ ^ θ := by
    have hθ1 : θ ≤ 1 := by change ((m : ℝ) - 1) / (2 * (m : ℝ)) ≤ 1; rw [div_le_one (by positivity)]; linarith
    calc (Δ + 1) ^ θ ≤ (2 * Δ) ^ θ := Real.rpow_le_rpow (by linarith) (by linarith) hθ0
      _ = (2 : ℝ) ^ θ * Δ ^ θ := Real.mul_rpow (by norm_num) hΔ0
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * Δ ^ θ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1) (Real.rpow_nonneg hΔ0 _)
      _ = 2 * Δ ^ θ := by simp
  have hfac1 : 1 ≤ Δ ^ θ * (Real.log (Δ + 2)) ^ (1 - θ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hΔ1 hθ0) (Real.one_le_rpow hlog1 h1θ0)
  have hrho : 1 + CB m * WseptExponent.CM m (cH m) (cW m) Δ ≤
      max (cLower m) (CUpper m) * Δ ^ θ * (Real.log (Δ + 2)) ^ (1 - θ) := by
    unfold WseptExponent.CM; rw [hθ_eq]
    have hA_nn : 0 ≤ WseptExponent.constA m (cH m) (cW m) := by
      unfold WseptExponent.constA
      have hcH0 : 0 < cH m := cH_pos hm0
      have hcW0 : 0 < cW m := cW_pos hm0
      have hden : 0 < 1 - 2 / ((m : ℝ) + 1) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
      positivity
    have hB_nn : 0 ≤ WseptExponent.constB m (cH m) := by
      unfold WseptExponent.constB; have := cH_pos hm0; positivity
    have hcm_le : 1 + CB m * (WseptExponent.constA m (cH m) (cW m) +
        WseptExponent.constB m (cH m) * (Δ + 1) ^ θ * (Real.log (Δ + 2)) ^ (1 - θ)) ≤
        CUpper m * (Δ ^ θ * (Real.log (Δ + 2)) ^ (1 - θ)) := by
      unfold CUpper
      set F := Δ ^ θ * (Real.log (Δ + 2)) ^ (1 - θ)
      have h1 : WseptExponent.constB m (cH m) * (Δ + 1) ^ θ * (Real.log (Δ + 2)) ^ (1 - θ) ≤
          2 * WseptExponent.constB m (cH m) * F := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDθ_le hB_nn)
          (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (Δ + 2)) (1 - θ))
        linarith
      have h2 : WseptExponent.constA m (cH m) (cW m) ≤ WseptExponent.constA m (cH m) (cW m) * F :=
        le_mul_of_one_le_right hA_nn hfac1
      calc 1 + CB m * (WseptExponent.constA m (cH m) (cW m) +
              WseptExponent.constB m (cH m) * (Δ + 1) ^ θ * (Real.log (Δ + 2)) ^ (1 - θ))
          ≤ F + CB m * (WseptExponent.constA m (cH m) (cW m) * F +
              2 * WseptExponent.constB m (cH m) * F) :=
            add_le_add hfac1 (mul_le_mul_of_nonneg_left (add_le_add h2 h1) (CB_nonneg hm))
        _ = (1 + CB m * (WseptExponent.constA m (cH m) (cW m) +
              2 * WseptExponent.constB m (cH m))) * F := by ring
    calc 1 + CB m * (WseptExponent.constA m (cH m) (cW m) +
            WseptExponent.constB m (cH m) * (Δ + 1) ^ θ * (Real.log (Δ + 2)) ^ (1 - θ))
        ≤ CUpper m * (Δ ^ θ * (Real.log (Δ + 2)) ^ (1 - θ)) := hcm_le
      _ ≤ max (cLower m) (CUpper m) * (Δ ^ θ * (Real.log (Δ + 2)) ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
      _ = max (cLower m) (CUpper m) * Δ ^ θ * (Real.log (Δ + 2)) ^ (1 - θ) := by ring
  refine ⟨fun n I ord hSCV hanti => ?_, lb_ratio_continuous m hm (by linarith)⟩
  exact le_trans (upper_general hm hΔ0 I hSCV ord hanti)
    (mul_le_mul_of_nonneg_right hrho ENNReal.toReal_nonneg)

/-- Log-free general weighted upper bound: `E[WSEPT] ≤ C_m^{LF} * (Δ+1)^((m-1)/(2m)) * OPT`. -/
theorem upper_general_log_free {m n : ℕ} (hm : 2 ≤ m) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (I : Instance n) (hSCV : I.SCVLe Δ) (ord : Fin n ≃ Fin n)
    (hanti : Antitone (fun k => (I.w (ord k) : ℝ) / I.mean (ord k))) :
    ((staticListPolicy (by omega : 0 < m) ord).cost (by omega : 0 < m) I).toReal ≤
      CUpperLF m * (Δ + 1) ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) *
        (OPT m n (by omega : 0 < m) I).toReal :=
  upper_general_of_eqRatio (by omega : 0 < m) I ord hanti
    (mul_nonneg (CUpperLF_pos hm).le (Real.rpow_nonneg (by linarith) _))
    fun t ht => upper_equal_ratio_log_free hm hΔ
      (subInstance I (prefixEmb ord t ht)) (subInstance_SCVLe I _ hSCV) (Equiv.refl _)

/-- **Log-free exact-exponent theorem (`Θ_m(Δ^((m-1)/(2m)))`)** using the single-cutoff
bound `upper_equal_ratio_log_free` and `lb_ratio_continuous`. -/
theorem main_log_free (m : ℕ) (hm : 2 ≤ m) :
    ∃ (c_m C_m : ℝ), 0 < c_m ∧ c_m ≤ C_m ∧
      ∀ {Δ : ℝ}, (2 : ℝ) ^ (2 * m) ≤ Δ →
        (∀ (n : ℕ) (I : Instance n) (ord : Fin n ≃ Fin n),
          I.SCVLe Δ →
          Antitone (fun k => (I.w (ord k) : ℝ) / I.mean (ord k)) →
          ((staticListPolicy (by omega : 0 < m) ord).cost (by omega : 0 < m) I).toReal ≤
            C_m * Δ ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) *
              (OPT m n (by omega : 0 < m) I).toReal) ∧
        (∃ (n : ℕ) (I : Instance n) (ord : Fin n ≃ Fin n),
          I.SCVLe Δ ∧
          Antitone (fun k => (I.w (ord k) : ℝ) / I.mean (ord k)) ∧
          0 < (OPT m n (by omega : 0 < m) I).toReal ∧
          c_m * Δ ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) *
            (OPT m n (by omega : 0 < m) I).toReal ≤
            ((staticListPolicy (by omega : 0 < m) ord).cost (by omega : 0 < m) I).toReal) := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine ⟨cLower m, max (cLower m) (2 * CUpperLF m), cLower_pos m, le_max_left _ _, fun {Δ} hΔ => ?_⟩
  have hΔ1 : 1 ≤ Δ := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 4 ≤ 2 * m)
    norm_num at this; linarith
  have hΔ0 : 0 ≤ Δ := by linarith
  set θ := ((m : ℝ) - 1) / (2 * (m : ℝ))
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by positivity)
  have hθ1 : θ ≤ 1 := by change ((m : ℝ) - 1) / (2 * (m : ℝ)) ≤ 1; rw [div_le_one (by positivity)]; linarith
  have hDθ_le : (Δ + 1) ^ θ ≤ 2 * Δ ^ θ := by
    calc (Δ + 1) ^ θ ≤ (2 * Δ) ^ θ := Real.rpow_le_rpow (by linarith) (by linarith) hθ0
      _ = (2 : ℝ) ^ θ * Δ ^ θ := Real.mul_rpow (by norm_num) hΔ0
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * Δ ^ θ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1) (Real.rpow_nonneg hΔ0 _)
      _ = 2 * Δ ^ θ := by simp
  have hρ_le : CUpperLF m * (Δ + 1) ^ θ ≤ max (cLower m) (2 * CUpperLF m) * Δ ^ θ := by
    calc CUpperLF m * (Δ + 1) ^ θ
        ≤ CUpperLF m * (2 * Δ ^ θ) := mul_le_mul_of_nonneg_left hDθ_le (CUpperLF_pos hm).le
      _ = 2 * CUpperLF m * Δ ^ θ := by ring
      _ ≤ max (cLower m) (2 * CUpperLF m) * Δ ^ θ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hΔ0 _)
  refine ⟨fun n I ord hSCV hanti =>
    le_trans (upper_general_log_free hm hΔ0 I hSCV ord hanti)
      (mul_le_mul_of_nonneg_right hρ_le ENNReal.toReal_nonneg),
    lb_ratio_continuous m hm (by linarith)⟩

end WseptFixedMachines
