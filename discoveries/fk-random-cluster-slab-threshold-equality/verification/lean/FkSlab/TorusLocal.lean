import FkSlab.LocalIntegral

/-!
# Almost-Everywhere Local Parameter Selection (`TorusLocal.lean`)

Formalizes the second part of §2 Lemma `local` of `notes/proof.tex`:
- `disc_anti_R`: monotonicity of `disc` in box radius `R`.
- `exists_in_Icc_avoiding_bad`: measure-theoretic union-bound helper on `[u, v]`.
- `exists_good_local_param`: given `[u, v] ⊂ (pc d q, 1)` and `0 < 3 * d^2 * δ < 1/2`,
  produces `p' ∈ Set.Icc u v` and constants `C₁, C₂ > 0` such that:
  1. `∀ R ≥ 3, disc hd R p' q ≤ C₁ * R^(-1/2)`
  2. `∀ n ≥ 1, ∀ S ≥ 3, ∀ Λ ⊇ B_{n+S}, ∀ ξ avoiding int(B_{n+S}),`
     `φ^ξ_{Λ, p', q}(eventU 0 ⌊n^δ⌋₊ n) ≤ C₂ * n^(-1/2) + 2 * |E(B_n)| * C₁ * S^(-1/2)`.
-/

namespace FkSlab

open scoped BigOperators ENNReal
open FinGraph MeasureTheory

/-! ### 1. Monotonicity of `disc` and Measure-Theoretic Selection Helper -/

/-- `disc` is nonincreasing in the box radius `R` (`1 ≤ R₁ ≤ R₂`). -/
lemma disc_anti_R {d R₁ R₂ : ℕ} (hd : 0 < d) (h1 : 1 ≤ R₁) (h12 : R₁ ≤ R₂)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    disc hd R₂ p q ≤ disc hd R₁ p q := by
  unfold disc
  apply Finset.sup'_le; intro i _
  exact (centralDisc_anti_R hd h1 h12 hp0 hp1 hq i).trans
    (Finset.le_sup' (f := centralDisc hd R₁ p q) (Finset.mem_univ i))

/-- Continuity of `t ↦ disc hd R t q` on any `[u, v] ⊂ (0, 1)`. -/
lemma continuousOn_disc {d R : ℕ} (hd : 0 < d) (hR : 1 ≤ R)
    {q u v : ℝ} (hq0 : 0 < q) (hu0 : 0 < u) (huv : u ≤ v) (hv1 : v < 1) :
    ContinuousOn (fun t => disc hd R t q) (Set.Icc u v) := by
  have hsub : Set.Icc u v ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun t ht => ⟨lt_of_lt_of_le hu0 ht.1, lt_of_le_of_lt ht.2 hv1⟩
  have hcont_c : ∀ i : Fin d, ContinuousOn (fun t => centralDisc hd R t q i) (Set.Icc u v) := by
    intro i; unfold centralDisc; simp only [hR, ↓reduceDIte]
    exact (((regionGraph (Box d R)).continuousOn_fkExpect (wiredPartition (Box d R)) hq0 _).mono hsub).sub
      (((regionGraph (Box d R)).continuousOn_fkExpect freePartition hq0 _).mono hsub)
  have hsup : ∀ (s : Finset (Fin d)) (hs : s.Nonempty),
      ContinuousOn (fun t => s.sup' hs (fun i => centralDisc hd R t q i)) (Set.Icc u v) := by
    intro s hs; induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simpa using hcont_c i
    | cons i s hi hs ih =>
      have heq : (fun t => (s.cons i hi).sup' (Finset.cons_nonempty hi)
            (fun j => centralDisc hd R t q j)) =
          (fun t => max (centralDisc hd R t q i) (s.sup' hs (fun j => centralDisc hd R t q j))) :=
        funext fun t => Finset.sup'_cons hs _
      rw [heq]; exact (hcont_c i).sup ih
  exact hsup Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩

/-- Markov inequality on `[u, v]` for a nonnegative continuous function. -/
lemma volume_superlevel_le_integral_div {u v : ℝ} (huv : u ≤ v)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc u v))
    (hf_nn : ∀ t ∈ Set.Icc u v, 0 ≤ f t) {B : ℝ} (hB : 0 < B) :
    (volume {t ∈ Set.Icc u v | B < f t}) ≤
      ENNReal.ofReal ((∫ t in u..v, f t) / B) := by
  let S : Set ℝ := {t ∈ Set.Icc u v | B < f t}
  have hS_meas : MeasurableSet S := by
    have hopen_sub : IsOpen ((Set.Icc u v).restrict f ⁻¹' Set.Ioi B) :=
      (continuousOn_iff_continuous_restrict.mp hf_cont).isOpen_preimage (Set.Ioi B) isOpen_Ioi
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hopen_sub
    have hS_eq : S = Set.Icc u v ∩ U := by
      ext t; constructor
      · rintro ⟨ht, hft⟩
        have hm : (⟨t, ht⟩ : Set.Icc u v) ∈ (Set.Icc u v).restrict f ⁻¹' Set.Ioi B := hft
        rw [← hU_eq] at hm; exact ⟨ht, hm⟩
      · rintro ⟨ht, htU⟩
        have hm : (⟨t, ht⟩ : Set.Icc u v) ∈ Subtype.val ⁻¹' U := htU
        rw [hU_eq] at hm; exact ⟨ht, hm⟩
    rw [hS_eq]; exact isClosed_Icc.measurableSet.inter hU_open.measurableSet
  have hS_sub : S ⊆ Set.Icc u v := fun _ ht => ht.1
  have hS_fin : volume S ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hS_sub)
  have hf_int : IntegrableOn f (Set.Icc u v) volume :=
    hf_cont.integrableOn_Icc
  have hmark : (volume S).toReal * B ≤ ∫ t in Set.Icc u v, f t := by
    calc (volume S).toReal * B
        = ∫ _t in S, B := by simp [Measure.real, mul_comm]
      _ ≤ ∫ t in S, f t := setIntegral_mono_on (integrableOn_const (hs := hS_fin))
          (hf_int.mono_set hS_sub) hS_meas (fun _ ht => ht.2.le)
      _ ≤ ∫ t in Set.Icc u v, f t :=
          setIntegral_mono_set hf_int (ae_restrict_of_forall_mem isClosed_Icc.measurableSet hf_nn)
            (Filter.Eventually.of_forall hS_sub)
  have heq_int : (∫ t in Set.Icc u v, f t) = ∫ t in u..v, f t := by
    rw [intervalIntegral.integral_of_le huv, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [heq_int] at hmark
  have hle : (volume S).toReal ≤ (∫ t in u..v, f t) / B := (le_div_iff₀ hB).mpr hmark
  rw [← ENNReal.ofReal_toReal hS_fin]
  exact ENNReal.ofReal_le_ofReal hle

/-- If a countable union of subsets `bad j ⊆ [u, v]` has total measure `< v - u`, then
there exists `p' ∈ [u, v]` avoiding every `bad j`. -/
lemma exists_in_Icc_avoiding_bad {u v : ℝ} (huv : u < v)
    (bad : ℕ → Set ℝ) {m : ℕ → ℝ} (hm_nn : ∀ j, 0 ≤ m j)
    (hbad_le : ∀ j, volume (bad j) ≤ ENNReal.ofReal (m j))
    (hsum_lt : ∀ N : ℕ, ∑ j ∈ Finset.range N, m j ≤ (v - u) / 2) :
    ∃ p' ∈ Set.Icc u v, ∀ j : ℕ, p' ∉ bad j := by
  have hunion_le : volume (⋃ j : ℕ, bad j) ≤ ENNReal.ofReal ((v - u) / 2) := by
    calc volume (⋃ j : ℕ, bad j)
        ≤ ∑' j : ℕ, volume (bad j) := measure_iUnion_le bad
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (m j) := ENNReal.tsum_le_tsum hbad_le
      _ ≤ ENNReal.ofReal ((v - u) / 2) := by
          rw [ENNReal.tsum_eq_iSup_sum]
          refine iSup_le fun s => ?_
          obtain ⟨N, hN⟩ := s.exists_nat_subset_range
          calc ∑ j ∈ s, ENNReal.ofReal (m j)
              ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (m j) := Finset.sum_le_sum_of_subset hN
            _ = ENNReal.ofReal (∑ j ∈ Finset.range N, m j) :=
                (ENNReal.ofReal_sum_of_nonneg fun j _ => hm_nn j).symm
            _ ≤ ENNReal.ofReal ((v - u) / 2) := ENNReal.ofReal_le_ofReal (hsum_lt N)
  have hlt : volume (⋃ j : ℕ, bad j) < volume (Set.Icc u v) := by
    rw [Real.volume_Icc]
    exact lt_of_le_of_lt hunion_le (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith))
  have hne : (Set.Icc u v \ ⋃ j : ℕ, bad j).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
    exact (not_le_of_gt hlt) (measure_mono hemp)
  obtain ⟨p', hp', hnot⟩ := hne
  exact ⟨p', hp', fun j hj => hnot (Set.mem_iUnion.mpr ⟨j, hj⟩)⟩

/-- Geometric series partial sum bound: for `0 < r < 1`, `∑ j < N, r^j ≤ 1 / (1 - r)`. -/
lemma sum_geom_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  have hsub : 0 < 1 - r := by linarith
  have h := geom_sum_mul r N
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  rw [le_div_iff₀ hsub]; nlinarith

/-! ### 2. Simultaneous Good Parameter `p'` in Any Compact `[u, v] ⊂ (pc d q, 1)` -/

set_option maxHeartbeats 800000 in
/-- **§2 Lemma `local` (good local parameter `p'`)**:
For any compact interval `[u, v] ⊂ (pc d q, 1)` (`u < v`, `d ≥ 1`, `q ≥ 1`) and any `δ > 0`
with `3 * d^2 * δ < 1/2`, there exist `p' ∈ [u, v]` and constants `C₁, C₂ > 0` such that:
1. `∀ R ≥ 3, disc hd R p' q ≤ C₁ * R^(-1/2)`.
2. For all `n ≥ 1`, `S ≥ 3`, any region `Λ ⊇ B_{n+S}`, and any `ξ` avoiding `int(B_{n+S})`,
   `φ^ξ_{Λ, p', q}(eventU 0 ⌊n^δ⌋₊ n) ≤ C₂ * n^(-1/2) + 2 * |E(B_n)| * C₁ * S^(-1/2)`. -/
theorem exists_good_local_param {d : ℕ} (hd : 0 < d) {q u v δ : ℝ}
    (hq : 1 ≤ q) (hpc_lt : pc d q < u) (huv : u < v) (hv1 : v < 1)
    (hδ_pos : 0 < δ) (hδ_small : 3 * (d : ℝ) ^ 2 * δ < 1 / 2) :
    ∃ (p' C₁ C₂ : ℝ), p' ∈ Set.Icc u v ∧ 0 < C₁ ∧ 0 < C₂ ∧
      (∀ (R : ℕ), 3 ≤ R → disc hd R p' q ≤ C₁ * (R : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      (∀ (n S : ℕ), 1 ≤ n → 3 ≤ S →
        ∀ {Λ : Finset (Site d)} (hsub : Box d (n + S) ⊆ Λ)
          (ξ : Setoid {x : Site d // x ∈ Λ})
          (_hξ_avoid : ∀ u' v' : {x : Site d // x ∈ Λ}, ξ.r u' v' →
            u' = v' ∨ (u'.1 ∉ Box d (n + S) ∧ v'.1 ∉ Box d (n + S)) ∨
            (u'.1 ∈ innerBoundary (Box d (n + S)) ∧ v'.1 ∈ innerBoundary (Box d (n + S))) ∨
            (u'.1 ∈ innerBoundary (Box d (n + S)) ∧ v'.1 ∉ Box d (n + S)) ∨
            (u'.1 ∉ Box d (n + S) ∧ v'.1 ∈ innerBoundary (Box d (n + S)))),
        (regionGraph Λ).fkEventProb ξ p' q
          (eventU (0 : Site d) ⌊(n : ℝ) ^ δ⌋₊ n
            (by intro w hw; rw [mem_translateRegion_iff] at hw; exact hsub (Box_subset_Box_lat (Nat.le_add_right n S) (by simpa using hw)))) ≤
        C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
        2 * ((inducedEdges (Box d n)).card : ℝ) * (C₁ * (S : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hu0 : 0 < u := lt_of_le_of_lt (show 0 ≤ pc d q from Real.sInf_nonneg fun _ hp => hp.1.1) hpc_lt
  have hvu_pos : 0 < v - u := by linarith
  obtain ⟨C_U, hCU_pos, htor_U⟩ := fk_torus_integrated_U_bound hd hq hpc_lt huv.le hv1
  -- Constant for `fk_integrated_disc_bound`: `∫ disc R ≤ C_d / R` for all `R ≥ 3`.
  let C_d : ℝ := (d : ℝ) * (d : ℝ) * (3 : ℝ) ^ (d - 1) * Real.log q * (2 : ℝ) ^ d + 1
  have hCd_pos : 0 < C_d := by
    have hlog : 0 ≤ Real.log q := Real.log_nonneg hq
    positivity
  have hdisc_int : ∀ R : ℕ, 3 ≤ R → (∫ t in u..v, disc hd R t q) ≤ C_d / (R : ℝ) := by
    intro R hR
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    refine (fk_integrated_disc_bound hd hR hq hu0 huv.le hv1).trans ?_
    have hnum : (2 * (R : ℝ) + 1) ^ (d - 1) ≤ (3 * (R : ℝ)) ^ (d - 1) := by
      have h1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hR_half : ((R : ℝ) / 2) ^ d ≤ (2 * ((R / 3 : ℕ) : ℝ) + 1) ^ d := by
      have h1 : R ≤ 4 * (R / 3) + 2 := by omega
      have h2 : (R : ℝ) ≤ 4 * ((R / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h1
      exact pow_le_pow_left₀ (by positivity) (by linarith) d
    have hpow_R : (R : ℝ) ^ (d - 1) / (R : ℝ) ^ d = 1 / (R : ℝ) := by
      have : (R : ℝ) ^ d = (R : ℝ) ^ (d - 1) * (R : ℝ) := by rw [← pow_succ, Nat.sub_add_cancel hd]
      rw [this]; field_simp
    have hlog : 0 ≤ Real.log q := Real.log_nonneg hq
    calc ((d : ℝ) * (d : ℝ) * (2 * (R : ℝ) + 1) ^ (d - 1) * Real.log q) /
            (2 * (2 * ((R / 3 : ℕ) : ℝ) + 1) ^ d)
        ≤ ((d : ℝ) * (d : ℝ) * (3 * (R : ℝ)) ^ (d - 1) * Real.log q) /
            (2 * ((R : ℝ) / 2) ^ d) := by gcongr
      _ = ((d : ℝ) * (d : ℝ) * (3 : ℝ) ^ (d - 1) * Real.log q * (2 : ℝ) ^ d / 2) *
            ((R : ℝ) ^ (d - 1) / (R : ℝ) ^ d) := by
          rw [mul_pow, div_pow]; field_simp
      _ = ((d : ℝ) * (d : ℝ) * (3 : ℝ) ^ (d - 1) * Real.log q * (2 : ℝ) ^ d / 2) / (R : ℝ) := by
          rw [hpow_R]; ring
      _ ≤ C_d / (R : ℝ) := by
          gcongr
          dsimp only [C_d]
          have : 0 ≤ (d : ℝ) * (d : ℝ) * (3 : ℝ) ^ (d - 1) * Real.log q * (2 : ℝ) ^ d := by positivity
          linarith
  -- Dyadic scales `R_j = 3 * 2^j` for `disc`, and `n_j = 2^j`, `k_j`, `S_j`, `M_j` for `U`.
  let R_seq (j : ℕ) : ℕ := 3 * 2 ^ j
  let n_seq (j : ℕ) : ℕ := 2 ^ j
  let k_seq (j : ℕ) : ℕ := min (n_seq j) ⌈(2 * (n_seq j : ℝ)) ^ δ⌉₊
  let S_seq (j : ℕ) : ℕ := 3 * (n_seq j) ^ (2 * d + 2)
  let M_seq (j : ℕ) : ℕ := n_seq j + S_seq j + 1
  -- Exponent gap `ε_U = 1/2 - 3 * d^2 * δ > 0`.
  let ε_U : ℝ := 1 / 2 - 3 * (d : ℝ) ^ 2 * δ
  have hε_pos : 0 < ε_U := by dsimp only [ε_U]; linarith
  let r₁ : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  let r₂ : ℝ := (2 : ℝ) ^ (-ε_U)
  have hr₁_pos : 0 ≤ r₁ := Real.rpow_nonneg (by norm_num) _
  have hr₁_lt1 : r₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr₂_pos : 0 ≤ r₂ := Real.rpow_nonneg (by norm_num) _
  have hr₂_lt1 : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  -- Threshold constants `K₁, K₂`.
  let K₁ : ℝ := 4 * C_d / ((v - u) * (1 - r₁)) + 1
  have hK₁_pos : 0 < K₁ := by
    have : 0 < 1 - r₁ := by linarith
    positivity
  let C_U' : ℝ := C_U * (4 : ℝ) ^ (3 * d ^ 2)
  let K₂ : ℝ := 4 * C_U' / ((v - u) * (1 - r₂)) + 1
  have hK₂_pos : 0 < K₂ := by
    have : 0 < 1 - r₂ := by linarith
    positivity
  -- Combine both dyadic families into a single `bad : ℕ → Set ℝ` (even = disc, odd = U).
  let bad₁ (j : ℕ) : Set ℝ :=
    {t ∈ Set.Icc u v | K₁ * (R_seq j : ℝ) ^ (-(1 / 2 : ℝ)) < disc hd (R_seq j) t q}
  let bad₂ (j : ℕ) : Set ℝ :=
    {t ∈ Set.Icc u v | K₂ * (n_seq j : ℝ) ^ (-(1 / 2 : ℝ)) <
      (torusGraph d (M_seq j)).fkEventProb freePartition t q
        (torus_eventU (k := k_seq j) (by dsimp only [M_seq]; omega : n_seq j ≤ M_seq j))}
  let bad (m : ℕ) : Set ℝ := if m % 2 = 0 then bad₁ (m / 2) else bad₂ (m / 2)
  let maj (m : ℕ) : ℝ :=
    if m % 2 = 0 then (C_d / K₁) * r₁ ^ (m / 2) else (C_U' / K₂) * r₂ ^ (m / 2)
  have hbad_le : ∀ m : ℕ, volume (bad m) ≤ ENNReal.ofReal (maj m) := by
    intro m; dsimp only [bad, maj]
    split_ifs with heven
    · set j := m / 2
      have hR3 : 3 ≤ R_seq j := by dsimp only [R_seq]; have := Nat.one_le_two_pow (n := j); omega
      have hR_pos : (0 : ℝ) < (R_seq j : ℝ) := by exact_mod_cast (by omega : 0 < R_seq j)
      have hB_pos : 0 < K₁ * (R_seq j : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
      have hmk := volume_superlevel_le_integral_div huv.le
        (continuousOn_disc hd (by omega) hq0 hu0 huv.le hv1)
        (fun t ht => disc_nonneg hd (R_seq j) (hu0.le.trans ht.1) (ht.2.trans hv1.le) hq) hB_pos
      refine hmk.trans (ENNReal.ofReal_le_ofReal ?_)
      have hint := hdisc_int (R_seq j) hR3
      have hpow : (R_seq j : ℝ) ^ (-(1 / 2 : ℝ)) ≤ r₁ ^ j := by
        dsimp only [R_seq, r₁]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show -(1 / 2 : ℝ) * (j : ℝ) = (j : ℝ) * (-(1 / 2 : ℝ)) by ring,
            Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        have h1 : (2 : ℝ) ^ j ≤ (3 * 2 ^ j : ℝ) := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); linarith
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by norm_num)
      have hdiv : (C_d / (R_seq j : ℝ)) / (K₁ * (R_seq j : ℝ) ^ (-(1 / 2 : ℝ))) =
          (C_d / K₁) * (R_seq j : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hrpow_mul : (R_seq j : ℝ) * (R_seq j : ℝ) ^ (-(1 / 2 : ℝ)) =
            (R_seq j : ℝ) ^ (1 / 2 : ℝ) := by
          have h1 := Real.rpow_add hR_pos (1 : ℝ) (-(1 / 2 : ℝ))
          rw [Real.rpow_one] at h1; rw [← h1]; norm_num
        rw [div_div, mul_comm K₁, ← mul_assoc, hrpow_mul, div_mul_eq_div_div,
            show C_d / (R_seq j : ℝ) ^ (1 / 2 : ℝ) = C_d * (R_seq j : ℝ) ^ (-(1 / 2 : ℝ)) by
              rw [Real.rpow_neg hR_pos.le, div_eq_mul_inv]]
        ring
      calc (∫ t in u..v, disc hd (R_seq j) t q) / (K₁ * (R_seq j : ℝ) ^ (-(1 / 2 : ℝ)))
          ≤ (C_d / (R_seq j : ℝ)) / (K₁ * (R_seq j : ℝ) ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = (C_d / K₁) * (R_seq j : ℝ) ^ (-(1 / 2 : ℝ)) := hdiv
        _ ≤ (C_d / K₁) * r₁ ^ j := by gcongr
    · set j := m / 2
      have hn_ge1 : 1 ≤ n_seq j := Nat.one_le_two_pow
      have hn_pos : (0 : ℝ) < (n_seq j : ℝ) := by exact_mod_cast hn_ge1
      have hk_ge1 : 1 ≤ k_seq j := by
        dsimp only [k_seq]
        have h1 : (1 : ℝ) ≤ (2 * (n_seq j : ℝ)) ^ δ := by
          have h1n : (1 : ℝ) ≤ (n_seq j : ℝ) := by exact_mod_cast hn_ge1
          exact Real.one_le_rpow (by linarith) hδ_pos.le
        have h2 : 1 ≤ ⌈(2 * (n_seq j : ℝ)) ^ δ⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
        exact le_min hn_ge1 h2
      have hk_le_n : k_seq j ≤ n_seq j := min_le_left _ _
      have hnM : n_seq j < M_seq j := by dsimp only [M_seq]; omega
      have hB_pos : 0 < K₂ * (n_seq j : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
      have hsub_Ioo : Set.Icc u v ⊆ Set.Ioo (0 : ℝ) 1 :=
        fun t ht => ⟨lt_of_lt_of_le hu0 ht.1, lt_of_le_of_lt ht.2 hv1⟩
      have hcont : ContinuousOn (fun t => (torusGraph d (M_seq j)).fkEventProb freePartition t q
          (torus_eventU (k := k_seq j) (le_of_lt hnM))) (Set.Icc u v) := by
        have heq : (fun t => (torusGraph d (M_seq j)).fkEventProb freePartition t q
            (torus_eventU (k := k_seq j) (le_of_lt hnM))) =
            (fun t => (torusGraph d (M_seq j)).fkExpect freePartition t q
              (fun ω => if torus_eventU (k := k_seq j) (le_of_lt hnM) ω then 1 else 0)) := by
          funext t; unfold fkEventProb fkExpect
          exact Finset.sum_congr rfl fun ω _ => by
            dsimp only; by_cases h : torus_eventU (k := k_seq j) (le_of_lt hnM) ω
            · rw [ite_eq_left h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_left h, mul_one]
            · rw [ite_eq_right h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_right h, mul_zero]
        rw [heq]; exact ((torusGraph d (M_seq j)).continuousOn_fkExpect freePartition hq0 _).mono hsub_Ioo
      have hmk := volume_superlevel_le_integral_div huv.le hcont
        (fun t ht => (torusGraph d (M_seq j)).fkEventProb_nonneg freePartition
          (hu0.le.trans ht.1) (ht.2.trans hv1.le) hq0 _) hB_pos
      refine hmk.trans (ENNReal.ofReal_le_ofReal ?_)
      have hint := htor_U (k_seq j) (n_seq j) (M_seq j) hk_ge1 hk_le_n hnM
      have hk_bound : (k_seq j : ℝ) ≤ 4 * (n_seq j : ℝ) ^ δ := by
        have h1 : (k_seq j : ℝ) ≤ (⌈(2 * (n_seq j : ℝ)) ^ δ⌉₊ : ℝ) := by
          dsimp only [k_seq]; exact_mod_cast (min_le_right _ _)
        have h2 : (⌈(2 * (n_seq j : ℝ)) ^ δ⌉₊ : ℝ) ≤ (2 * (n_seq j : ℝ)) ^ δ + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have h3 : (1 : ℝ) ≤ (2 * (n_seq j : ℝ)) ^ δ := by
          have h1n : (1 : ℝ) ≤ (n_seq j : ℝ) := by exact_mod_cast hn_ge1
          exact Real.one_le_rpow (by linarith) hδ_pos.le
        have h4 : (2 : ℝ) ^ δ ≤ 2 := by
          have : δ ≤ 1 := by
            have : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.pow_pos hd
            nlinarith
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) this).trans (by norm_num)
        calc (k_seq j : ℝ) ≤ 2 * (2 * (n_seq j : ℝ)) ^ δ := by linarith
          _ = 2 * ((2 : ℝ) ^ δ * (n_seq j : ℝ) ^ δ) := by rw [Real.mul_rpow (by norm_num) hn_pos.le]
          _ ≤ 2 * (2 * (n_seq j : ℝ) ^ δ) := by gcongr
          _ = 4 * (n_seq j : ℝ) ^ δ := by ring
      have hk_pow : (k_seq j : ℝ) ^ (3 * d ^ 2) ≤ (4 : ℝ) ^ (3 * d ^ 2) * (n_seq j : ℝ) ^ (3 * (d : ℝ) ^ 2 * δ) := by
        calc (k_seq j : ℝ) ^ (3 * d ^ 2)
            ≤ (4 * (n_seq j : ℝ) ^ δ) ^ (3 * d ^ 2) := pow_le_pow_left₀ (by positivity) hk_bound _
          _ = (4 : ℝ) ^ (3 * d ^ 2) * ((n_seq j : ℝ) ^ δ) ^ (3 * d ^ 2) := mul_pow _ _ _
          _ = (4 : ℝ) ^ (3 * d ^ 2) * (n_seq j : ℝ) ^ (3 * (d : ℝ) ^ 2 * δ) := by
              congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
              congr 1; push_cast; ring
      have hdiv : (C_U' * (n_seq j : ℝ) ^ (3 * (d : ℝ) ^ 2 * δ) / (n_seq j : ℝ)) /
            (K₂ * (n_seq j : ℝ) ^ (-(1 / 2 : ℝ))) = (C_U' / K₂) * r₂ ^ j := by
        have h1 : (n_seq j : ℝ) ^ (3 * (d : ℝ) ^ 2 * δ) / (n_seq j : ℝ) / (n_seq j : ℝ) ^ (-(1 / 2 : ℝ)) =
            (n_seq j : ℝ) ^ (-ε_U) := by
          have hs1 := Real.rpow_sub hn_pos (3 * (d : ℝ) ^ 2 * δ) (1 : ℝ)
          rw [Real.rpow_one] at hs1
          rw [← hs1, ← Real.rpow_sub hn_pos]
          congr 1; dsimp only [ε_U]; ring
        have h2 : (n_seq j : ℝ) ^ (-ε_U) = r₂ ^ j := by
          dsimp only [n_seq, r₂]
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) j,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              show (j : ℝ) * (-ε_U) = (-ε_U) * (j : ℝ) by ring,
              Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        calc _ = (C_U' / K₂) * ((n_seq j : ℝ) ^ (3 * (d : ℝ) ^ 2 * δ) / (n_seq j : ℝ) / (n_seq j : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
          _ = (C_U' / K₂) * r₂ ^ j := by rw [h1, h2]
      calc (∫ t in u..v, (torusGraph d (M_seq j)).fkEventProb freePartition t q
              (torus_eventU (k := k_seq j) (le_of_lt hnM))) / (K₂ * (n_seq j : ℝ) ^ (-(1 / 2 : ℝ)))
          ≤ (C_U * (k_seq j : ℝ) ^ (3 * d ^ 2) / (n_seq j : ℝ)) / (K₂ * (n_seq j : ℝ) ^ (-(1 / 2 : ℝ))) := by gcongr
        _ ≤ (C_U' * (n_seq j : ℝ) ^ (3 * (d : ℝ) ^ 2 * δ) / (n_seq j : ℝ)) / (K₂ * (n_seq j : ℝ) ^ (-(1 / 2 : ℝ))) := by
            refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hn_pos.le) hB_pos.le
            dsimp only [C_U']
            exact (mul_le_mul_of_nonneg_left hk_pow hCU_pos.le).trans_eq (by ring)
        _ = (C_U' / K₂) * r₂ ^ j := hdiv
  have hsum_lt : ∀ N : ℕ, ∑ m ∈ Finset.range N, maj m ≤ (v - u) / 2 := by
    intro N
    have hsplit : ∑ m ∈ Finset.range N, maj m ≤
        (∑ j ∈ Finset.range N, (C_d / K₁) * r₁ ^ j) +
        (∑ j ∈ Finset.range N, (C_U' / K₂) * r₂ ^ j) := by
      have h1 : ∑ m ∈ Finset.range N, maj m =
          (∑ m ∈ (Finset.range N).filter (fun m => m % 2 = 0), (C_d / K₁) * r₁ ^ (m / 2)) +
          (∑ m ∈ (Finset.range N).filter (fun m => m % 2 ≠ 0), (C_U' / K₂) * r₂ ^ (m / 2)) := by
        dsimp only [maj]
        rw [Finset.sum_ite]
      rw [h1]; apply add_le_add
      · have hmap : ∑ m ∈ (Finset.range N).filter (fun m => m % 2 = 0), (C_d / K₁) * r₁ ^ (m / 2) =
            ∑ j ∈ ((Finset.range N).filter (fun m => m % 2 = 0)).image (· / 2), (C_d / K₁) * r₁ ^ j := by
          symm
          refine Finset.sum_image fun a ha b hb hab => by
            have ha0 := (Finset.mem_filter.mp ha).2
            have hb0 := (Finset.mem_filter.mp hb).2
            omega
        rw [hmap]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega))
          (fun _ _ _ => by positivity)
      · have hmap : ∑ m ∈ (Finset.range N).filter (fun m => m % 2 ≠ 0), (C_U' / K₂) * r₂ ^ (m / 2) =
            ∑ j ∈ ((Finset.range N).filter (fun m => m % 2 ≠ 0)).image (· / 2), (C_U' / K₂) * r₂ ^ j := by
          symm
          refine Finset.sum_image fun a ha b hb hab => by
            have ha1 := (Finset.mem_filter.mp ha).2
            have hb1 := (Finset.mem_filter.mp hb).2
            omega
        rw [hmap]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega))
          (fun _ _ _ => by positivity)
    have hG1 : ∑ j ∈ Finset.range N, (C_d / K₁) * r₁ ^ j ≤ (v - u) / 4 := by
      rw [← Finset.mul_sum]
      calc (C_d / K₁) * ∑ j ∈ Finset.range N, r₁ ^ j
          ≤ (C_d / K₁) * (1 / (1 - r₁)) := by gcongr; exact sum_geom_le_inv hr₁_pos hr₁_lt1 N
        _ = C_d / (K₁ * (1 - r₁)) := by rw [div_mul_div_comm, mul_one]
        _ ≤ (v - u) / 4 := by
            have h1r : 0 < 1 - r₁ := by linarith
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hK : 4 * C_d / ((v - u) * (1 - r₁)) ≤ K₁ := by dsimp only [K₁]; linarith
            have := (div_le_iff₀ (by positivity : 0 < (v - u) * (1 - r₁))).mp hK
            nlinarith
    have hG2 : ∑ j ∈ Finset.range N, (C_U' / K₂) * r₂ ^ j ≤ (v - u) / 4 := by
      rw [← Finset.mul_sum]
      calc (C_U' / K₂) * ∑ j ∈ Finset.range N, r₂ ^ j
          ≤ (C_U' / K₂) * (1 / (1 - r₂)) := by gcongr; exact sum_geom_le_inv hr₂_pos hr₂_lt1 N
        _ = C_U' / (K₂ * (1 - r₂)) := by rw [div_mul_div_comm, mul_one]
        _ ≤ (v - u) / 4 := by
            have h1r : 0 < 1 - r₂ := by linarith
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hK : 4 * C_U' / ((v - u) * (1 - r₂)) ≤ K₂ := by dsimp only [K₂]; linarith
            have := (div_le_iff₀ (by positivity : 0 < (v - u) * (1 - r₂))).mp hK
            nlinarith
    linarith
  obtain ⟨p', hp', hgood⟩ := exists_in_Icc_avoiding_bad huv bad
    (fun m => by dsimp only [maj]; split_ifs <;> positivity) hbad_le hsum_lt
  have hp'0 : 0 < p' := lt_of_lt_of_le hu0 hp'.1
  have hp'1 : p' < 1 := lt_of_le_of_lt hp'.2 hv1
  have hgood₁ : ∀ j : ℕ, disc hd (R_seq j) p' q ≤ K₁ * (R_seq j : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro j; have h := hgood (2 * j)
    dsimp only [bad] at h; rw [ite_eq_left (by omega)] at h
    rw [show 2 * j / 2 = j by omega] at h
    exact le_of_not_gt fun hgt => h ⟨hp', hgt⟩
  have hgood₂ : ∀ j : ℕ, (torusGraph d (M_seq j)).fkEventProb freePartition p' q
      (torus_eventU (k := k_seq j) (by dsimp only [M_seq]; omega : n_seq j ≤ M_seq j)) ≤
      K₂ * (n_seq j : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro j; have h := hgood (2 * j + 1)
    dsimp only [bad] at h; rw [ite_eq_right (by omega)] at h
    rw [show (2 * j + 1) / 2 = j by omega] at h
    exact le_of_not_gt fun hgt => h ⟨hp', hgt⟩
  -- Choose final constants `C₁`, `C₂` covering all `R ≥ 3` and all `n ≥ 1`.
  let C₁ : ℝ := 2 * K₁
  have hC₁_pos : 0 < C₁ := by positivity
  have hdisc_all : ∀ R : ℕ, 3 ≤ R → disc hd R p' q ≤ C₁ * (R : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro R hR
    -- Find `j` with `R_seq j ≤ R < 2 * R_seq j`.
    have hex : ∃ j : ℕ, R_seq j ≤ R ∧ R < 2 * R_seq j := by
      let j := Nat.log 2 (R / 3)
      refine ⟨j, ?_, ?_⟩
      · have hpw := Nat.pow_log_le_self 2 (by omega : R / 3 ≠ 0)
        have hle_q : 2 ^ j ≤ R / 3 := hpw
        have hdiv_r := Nat.div_add_mod R 3
        change 3 * 2 ^ j ≤ R
        omega
      · have hpw := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (R / 3)
        dsimp only [R_seq]; rw [pow_succ'] at hpw
        have hlt_q : R / 3 < 2 * 2 ^ j := hpw
        have hdiv_r := Nat.div_add_mod R 3
        have hmod_r : R % 3 < 3 := Nat.mod_lt R (by norm_num)
        change R < 2 * (3 * 2 ^ j)
        omega
    obtain ⟨j, hle, hlt⟩ := hex
    have hRj3 : 3 ≤ R_seq j := by dsimp only [R_seq]; have := Nat.one_le_two_pow (n := j); omega
    have hRj_pos : (0 : ℝ) < (R_seq j : ℝ) := by exact_mod_cast (by omega : 0 < R_seq j)
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    calc disc hd R p' q
        ≤ disc hd (R_seq j) p' q := disc_anti_R hd (by omega) hle hp'0 hp'1 hq
      _ ≤ K₁ * (R_seq j : ℝ) ^ (-(1 / 2 : ℝ)) := hgood₁ j
      _ ≤ K₁ * ((R : ℝ) / 2) ^ (-(1 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hK₁_pos.le
          have hR_le : (R : ℝ) ≤ 2 * (R_seq j : ℝ) := by exact_mod_cast hlt.le
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      _ = K₁ * (2 : ℝ) ^ (1 / 2 : ℝ) * (R : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.div_rpow hR_pos.le (by norm_num), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg,
              mul_comm ((R : ℝ) ^ (-(1 / 2 : ℝ))), ← mul_assoc]
      _ ≤ C₁ * (R : ℝ) ^ (-(1 / 2 : ℝ)) := by
          dsimp only [C₁]
          have hsq : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (by norm_num)
          exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hR_pos.le _)
  -- Also handle the finite threshold `n₀` where `⌈(2n)^δ⌉₊ ≤ n` (holds whenever `n ≥ 16` since `δ < 1/2`).
  let C₂ : ℝ := max (20 : ℝ) (2 * K₂ + 4 * (d : ℝ) * (3 : ℝ) ^ d * C₁)
  refine ⟨p', C₁, C₂, hp', hC₁_pos, lt_of_lt_of_le (by norm_num) (le_max_left _ _), hdisc_all, ?_⟩
  intro n S hn hS Λ hsub ξ hξ_avoid
  by_cases hsmall : n < 16
  · have hp_le1 : (regionGraph Λ).fkEventProb ξ p' q
        (eventU (0 : Site d) ⌊(n : ℝ) ^ δ⌋₊ n
          (by intro w hw; rw [mem_translateRegion_iff] at hw; exact hsub (Box_subset_Box_lat (Nat.le_add_right n S) (by simpa using hw)))) ≤ 1 :=
      (regionGraph Λ).fkEventProb_le_one ξ hp'0.le hp'1.le hq0 _
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 : (1 : ℝ) ≤ C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hn_half : (n : ℝ) ^ (1 / 2 : ℝ) ≤ 4 := by
        calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (16 : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hsmall.le) (by norm_num)
          _ = 4 := by
              rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
      have hge20 : (4 : ℝ) ≤ C₂ := (by norm_num : (4 : ℝ) ≤ 20).trans (le_max_left _ _)
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      linarith
    have hnn : 0 ≤ 2 * ((inducedEdges (Box d n)).card : ℝ) * (C₁ * (S : ℝ) ^ (-(1 / 2 : ℝ))) := by positivity
    linarith
  · push Not at hsmall
    let j := Nat.log 2 n
    have hnj_le : n_seq j ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 * n_seq j := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      dsimp only [n_seq]; rw [pow_succ'] at this; omega
    have hnj_ge8 : 8 ≤ n_seq j := by omega
    have hnj_pos : (0 : ℝ) < (n_seq j : ℝ) := by exact_mod_cast (by omega : 0 < n_seq j)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    -- Check `⌊n^δ⌋₊ ≤ k_seq j ≤ n_seq j` (using `δ ≤ 1/2` and `n_seq j ≥ 8`).
    have hδ_le_half : δ ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.pow_pos hd
      nlinarith
    have hk_le_nj : ⌈(2 * (n_seq j : ℝ)) ^ δ⌉₊ ≤ n_seq j := by
      refine Nat.ceil_le.mpr ?_
      have h1 : (2 * (n_seq j : ℝ)) ^ δ ≤ (2 * (n_seq j : ℝ)) ^ (1 / 2 : ℝ) := by
        have h1n : (1 : ℝ) ≤ (n_seq j : ℝ) := by exact_mod_cast (show 1 ≤ n_seq j by omega)
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hδ_le_half
      have h2 : (2 * (n_seq j : ℝ)) ^ (1 / 2 : ℝ) ≤ (n_seq j : ℝ) := by
        have hsq_eq : ((n_seq j : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = (n_seq j : ℝ) := by
          rw [← Real.rpow_natCast (n_seq j : ℝ) 2, ← Real.rpow_mul hnj_pos.le]; norm_num
        rw [← hsq_eq]
        exact Real.rpow_le_rpow (by positivity) (by nlinarith [show (8 : ℝ) ≤ (n_seq j : ℝ) by exact_mod_cast hnj_ge8]) (by norm_num)
      exact h1.trans h2
    have hkj_eq : k_seq j = ⌈(2 * (n_seq j : ℝ)) ^ δ⌉₊ := min_eq_right hk_le_nj
    have hfloor_le : ⌊(n : ℝ) ^ δ⌋₊ ≤ k_seq j := by
      rw [hkj_eq]
      exact (Nat.floor_le_ceil _).trans (Nat.ceil_mono (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hn_lt.le) hδ_pos.le))
    -- By `eventU_mono_anti`, `U(⌊n^δ⌋₊, n) ⊆ U(k_seq j, n_seq j)`.
    have hU_mono : (regionGraph Λ).fkEventProb ξ p' q
          (eventU (0 : Site d) ⌊(n : ℝ) ^ δ⌋₊ n
            (by intro w hw; rw [mem_translateRegion_iff] at hw; exact hsub (Box_subset_Box_lat (Nat.le_add_right n S) (by simpa using hw)))) ≤
        (regionGraph Λ).fkEventProb ξ p' q
          (eventU (0 : Site d) (k_seq j) (n_seq j)
            (by intro w hw; rw [mem_translateRegion_iff] at hw; exact hsub (Box_subset_Box_lat (by omega : n_seq j ≤ n + S) (by simpa using hw)))) := by
      unfold fkEventProb
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hω : eventU (0 : Site d) ⌊(n : ℝ) ^ δ⌋₊ n
          (by intro w hw; rw [mem_translateRegion_iff] at hw; exact hsub (Box_subset_Box_lat (Nat.le_add_right n S) (by simpa using hw))) ω
      · have hω' := eventU_mono_anti (0 : Site d) hfloor_le hnj_le (min_le_left _ _) _ ω hω
        rw [ite_eq_left hω, ite_eq_left hω']
      · rw [ite_eq_right hω]; split_ifs
        · exact (regionGraph Λ).fkProb_nonneg ξ hp'0.le hp'1.le hq0 ω
        · rfl
    -- Compare `U(k_seq j, n_seq j)` in `Λ` to `𝕋_{M_seq j}` via buffer `S' = min S (S_seq j)`.
    let S' : ℕ := min S (S_seq j)
    have hS'_ge3 : 3 ≤ S' := by
      dsimp only [S', S_seq]
      have : 1 ≤ (n_seq j) ^ (2 * d + 2) := Nat.one_le_pow _ _ (by omega)
      exact le_min hS (by omega)
    have hS'_le_M : n_seq j + S' ≤ M_seq j := by
      dsimp only [M_seq, S']; have := min_le_right S (S_seq j); omega
    have hsub_S' : Box d (n_seq j + S') ⊆ Λ := fun w hw => hsub (Box_subset_Box_lat (by
      dsimp only [S']; have := min_le_left S (S_seq j); omega) hw)
    -- Use `hξ_avoid` only via `fk_region_any_event_diff_free`? WAIT: `hξ_avoid` holds for `B_{n+S}` (`B_{n_seq j + S'} ⊆ B_{n+S}`),
    -- so `ξ` automatically avoids `int(B_{n_seq j + S'})`!
    have hξ_avoid' : ∀ u' v' : {x : Site d // x ∈ Λ}, ξ.r u' v' →
        u' = v' ∨ (u'.1 ∉ Box d (n_seq j + S') ∧ v'.1 ∉ Box d (n_seq j + S')) ∨
        (u'.1 ∈ innerBoundary (Box d (n_seq j + S')) ∧ v'.1 ∈ innerBoundary (Box d (n_seq j + S'))) ∨
        (u'.1 ∈ innerBoundary (Box d (n_seq j + S')) ∧ v'.1 ∉ Box d (n_seq j + S')) ∨
        (u'.1 ∉ Box d (n_seq j + S') ∧ v'.1 ∈ innerBoundary (Box d (n_seq j + S'))) := by
      intro u' v' hr
      have hsub_box : Box d (n_seq j + S') ⊆ Box d (n + S) :=
        Box_subset_Box_lat (by dsimp only [S']; have := min_le_left S (S_seq j); omega)
      have hnot_in : ∀ w : Site d, w ∈ innerBoundary (Box d (n + S)) →
          w ∉ Box d (n_seq j + S') ∨ w ∈ innerBoundary (Box d (n_seq j + S')) := by
        intro w hw; by_cases hm : w ∈ Box d (n_seq j + S')
        · right; rw [mem_innerBoundary_Box_iff] at hw ⊢
          obtain ⟨_, i, hi | hi⟩ := hw
          · exact ⟨hm, i, Or.inl (by have := mem_Box_iff.mp hm i; have := min_le_left S (S_seq j); omega)⟩
          · exact ⟨hm, i, Or.inr (by have := mem_Box_iff.mp hm i; have := min_le_left S (S_seq j); omega)⟩
        · exact Or.inl hm
      rcases hξ_avoid u' v' hr with rfl | ⟨hu', hv'⟩ | ⟨hu', hv'⟩ | ⟨hu', hv'⟩ | ⟨hu', hv'⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨fun h => hu' (hsub_box h), fun h => hv' (hsub_box h)⟩)
      · rcases hnot_in u'.1 hu' with h1 | h1 <;> rcases hnot_in v'.1 hv' with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · rcases hnot_in u'.1 hu' with h1 | h1
        · exact Or.inr (Or.inl ⟨h1, fun h => hv' (hsub_box h)⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, fun h => hv' (hsub_box h)⟩)))
      · rcases hnot_in v'.1 hv' with h2 | h2
        · exact Or.inr (Or.inl ⟨fun h => hu' (hsub_box h), h2⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fun h => hu' (hsub_box h), h2⟩)))
    let A_j : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d (n_seq j))} → Prop :=
      eventU (0 : Site d) (k_seq j) (n_seq j) (by intro w hw; rw [mem_translateRegion_iff] at hw; simpa using hw)
    have hcmp1 := fk_region_any_event_diff_free hd (by omega : 1 ≤ S') hsub_S' ξ hξ_avoid' hp'0 hp'1 hq A_j
    have hcmp2 := torus_any_event_diff_free_auto hd (by omega : 1 ≤ S') hS'_le_M hp'0 hp'1 hq A_j
    have hdiff_U : (regionGraph Λ).fkEventProb ξ p' q
          (eventU (0 : Site d) (k_seq j) (n_seq j)
            (by intro w hw; rw [mem_translateRegion_iff] at hw; exact hsub (Box_subset_Box_lat (by omega : n_seq j ≤ n + S) (by simpa using hw)))) ≤
        (torusGraph d (M_seq j)).fkEventProb freePartition p' q
          (torus_eventU (k := k_seq j) (by dsimp only [M_seq]; omega : n_seq j ≤ M_seq j)) +
        2 * ((inducedEdges (Box d (n_seq j))).card : ℝ) * disc hd S' p' q := by
      have h1 : (regionGraph Λ).fkEventProb ξ p' q
            (eventU (0 : Site d) (k_seq j) (n_seq j)
              (by intro w hw; rw [mem_translateRegion_iff] at hw; exact hsub (Box_subset_Box_lat (by omega : n_seq j ≤ n + S) (by simpa using hw)))) -
          (regionGraph (Box d (n_seq j + S'))).fkEventProb freePartition p' q
            (fun ω => A_j (fun e => ω ⟨e.1, by
              rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
              rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right _ _) h1', h2'⟩,
                Box_subset_Box_lat (Nat.le_add_right _ _) hd'⟩⟩)) ≤
          ((inducedEdges (Box d (n_seq j))).card : ℝ) * disc hd S' p' q :=
        (abs_le.mp hcmp1).2
      have h2_raw := (abs_le.mp hcmp2).1
      have h2 : (regionGraph (Box d (n_seq j + S'))).fkEventProb freePartition p' q
            (fun ω => A_j (fun e => ω ⟨e.1, by
              rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
              rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right _ _) h1', h2'⟩,
                Box_subset_Box_lat (Nat.le_add_right _ _) hd'⟩⟩)) -
          (torusGraph d (M_seq j)).fkEventProb freePartition p' q
            (torus_eventU (k := k_seq j) (by dsimp only [M_seq]; omega : n_seq j ≤ M_seq j)) ≤
          ((inducedEdges (Box d (n_seq j))).card : ℝ) * disc hd S' p' q := by
        dsimp only at h2_raw
        have hEqT : (torusGraph d (M_seq j)).fkEventProb freePartition p' q
              (torus_eventU (k := k_seq j) (by dsimp only [M_seq]; omega : n_seq j ≤ M_seq j)) =
            (torusGraph d (M_seq j)).fkEventProb freePartition p' q
              (fun ω => A_j (fun e => ω ((torusBoxEdgeEquiv hS'_le_M).symm ⟨e.1, by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (Nat.le_add_right _ _) h1', h2'⟩,
                  Box_subset_Box_lat (Nat.le_add_right _ _) hd'⟩⟩).1)) := rfl
        rw [hEqT]; linarith
      linarith
    have hEnj_le_En : ((inducedEdges (Box d (n_seq j))).card : ℝ) ≤ ((inducedEdges (Box d n)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (show inducedEdges (Box d (n_seq j)) ⊆ inducedEdges (Box d n) by
        intro e he; rcases Finset.mem_filter.mp he with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat hnj_le h1, h2⟩,
          Box_subset_Box_lat hnj_le hd'⟩)
    have hS'_split : (S' : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (S : ℝ) ^ (-(1 / 2 : ℝ)) + (S_seq j : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [S']; by_cases hle : S ≤ S_seq j
      · rw [min_eq_left hle]; linarith [Real.rpow_nonneg (Nat.cast_nonneg (S_seq j)) (-(1 / 2 : ℝ))]
      · rw [min_eq_right (le_of_not_ge hle)]; linarith [Real.rpow_nonneg (Nat.cast_nonneg S) (-(1 / 2 : ℝ))]
    -- Bound the `S_seq j` error term by `2 * d * 3^d * C₁ * n_seq j ^ (-1/2)`.
    have hSj_term : 2 * ((inducedEdges (Box d (n_seq j))).card : ℝ) * (C₁ * (S_seq j : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        2 * (d : ℝ) * (3 : ℝ) ^ d * C₁ * (n_seq j : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hcard_e : ((inducedEdges (Box d (n_seq j))).card : ℝ) ≤ (d : ℝ) * (3 * (n_seq j : ℝ)) ^ d := by
        have h1 : (inducedEdges (Box d (n_seq j))).card ≤ d * (2 * n_seq j + 1) ^ d := by
          simpa [card_Box] using card_inducedEdges_Box_le d (n_seq j)
        have h2 : (2 * n_seq j + 1) ^ d ≤ (3 * n_seq j) ^ d :=
          Nat.pow_le_pow_left (by omega) d
        exact_mod_cast (h1.trans (Nat.mul_le_mul_left d h2))
      have hSj_pow : (S_seq j : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n_seq j : ℝ) ^ (-(d + 1 : ℝ)) := by
        have hge : (n_seq j : ℝ) ^ (2 * d + 2) ≤ (S_seq j : ℝ) := by
          dsimp only [S_seq]; push_cast
          have : 0 ≤ (n_seq j : ℝ) ^ (2 * d + 2) := by positivity
          linarith
        calc (S_seq j : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ ((n_seq j : ℝ) ^ (2 * d + 2)) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hge (by norm_num)
          _ = (n_seq j : ℝ) ^ (-(d + 1 : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hnj_pos.le]
              congr 1; push_cast; ring
      have hpow_comb : (n_seq j : ℝ) ^ d * (n_seq j : ℝ) ^ (-(d + 1 : ℝ)) ≤
          (n_seq j : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hnj_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n_seq j)) (by linarith)
      calc 2 * ((inducedEdges (Box d (n_seq j))).card : ℝ) * (C₁ * (S_seq j : ℝ) ^ (-(1 / 2 : ℝ)))
          ≤ 2 * ((d : ℝ) * (3 * (n_seq j : ℝ)) ^ d) * (C₁ * (n_seq j : ℝ) ^ (-(d + 1 : ℝ))) := by gcongr
        _ = 2 * (d : ℝ) * (3 : ℝ) ^ d * C₁ * ((n_seq j : ℝ) ^ d * (n_seq j : ℝ) ^ (-(d + 1 : ℝ))) := by
            rw [mul_pow]; ring
        _ ≤ 2 * (d : ℝ) * (3 : ℝ) ^ d * C₁ * (n_seq j : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
    have hnj_to_n : (n_seq j : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have h1 : (n : ℝ) / 2 ≤ (n_seq j : ℝ) := by
        have : (n : ℝ) ≤ 2 * (n_seq j : ℝ) := by exact_mod_cast hn_lt.le
        linarith
      calc (n_seq j : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ ((n : ℝ) / 2) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.div_rpow hn_pos.le (by norm_num), div_eq_mul_inv,
                ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; ring
        _ ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            have : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (by norm_num)
            gcongr
    calc (regionGraph Λ).fkEventProb ξ p' q
            (eventU (0 : Site d) ⌊(n : ℝ) ^ δ⌋₊ n
              (by intro w hw; rw [mem_translateRegion_iff] at hw; exact hsub (Box_subset_Box_lat (Nat.le_add_right n S) (by simpa using hw))))
        ≤ (torusGraph d (M_seq j)).fkEventProb freePartition p' q
            (torus_eventU (k := k_seq j) (by dsimp only [M_seq]; omega : n_seq j ≤ M_seq j)) +
          2 * ((inducedEdges (Box d (n_seq j))).card : ℝ) * (C₁ * (S' : ℝ) ^ (-(1 / 2 : ℝ))) :=
        hU_mono.trans (hdiff_U.trans (add_le_add_right
          (mul_le_mul_of_nonneg_left (hdisc_all S' hS'_ge3) (by positivity)) _))
      _ ≤ K₂ * (n_seq j : ℝ) ^ (-(1 / 2 : ℝ)) +
          2 * ((inducedEdges (Box d (n_seq j))).card : ℝ) * (C₁ * (S_seq j : ℝ) ^ (-(1 / 2 : ℝ))) +
          2 * ((inducedEdges (Box d n)).card : ℝ) * (C₁ * (S : ℝ) ^ (-(1 / 2 : ℝ))) := by
          have h2 := hgood₂ j
          have hsplit' : 2 * ((inducedEdges (Box d (n_seq j))).card : ℝ) * (C₁ * (S' : ℝ) ^ (-(1 / 2 : ℝ))) ≤
              2 * ((inducedEdges (Box d (n_seq j))).card : ℝ) * (C₁ * (S_seq j : ℝ) ^ (-(1 / 2 : ℝ))) +
              2 * ((inducedEdges (Box d n)).card : ℝ) * (C₁ * (S : ℝ) ^ (-(1 / 2 : ℝ))) := by
            calc _ ≤ 2 * ((inducedEdges (Box d (n_seq j))).card : ℝ) *
                    (C₁ * ((S : ℝ) ^ (-(1 / 2 : ℝ)) + (S_seq j : ℝ) ^ (-(1 / 2 : ℝ)))) := by gcongr
              _ = 2 * ((inducedEdges (Box d (n_seq j))).card : ℝ) * (C₁ * (S_seq j : ℝ) ^ (-(1 / 2 : ℝ))) +
                  2 * ((inducedEdges (Box d (n_seq j))).card : ℝ) * (C₁ * (S : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
              _ ≤ _ := by gcongr
          linarith
      _ ≤ (K₂ + 2 * (d : ℝ) * (3 : ℝ) ^ d * C₁) * (n_seq j : ℝ) ^ (-(1 / 2 : ℝ)) +
          2 * ((inducedEdges (Box d n)).card : ℝ) * (C₁ * (S : ℝ) ^ (-(1 / 2 : ℝ))) := by linarith
      _ ≤ (2 * K₂ + 4 * (d : ℝ) * (3 : ℝ) ^ d * C₁) * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
          2 * ((inducedEdges (Box d n)).card : ℝ) * (C₁ * (S : ℝ) ^ (-(1 / 2 : ℝ))) := by
          have : (K₂ + 2 * (d : ℝ) * (3 : ℝ) ^ d * C₁) * (n_seq j : ℝ) ^ (-(1 / 2 : ℝ)) ≤
              (2 * K₂ + 4 * (d : ℝ) * (3 : ℝ) ^ d * C₁) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            calc _ ≤ (K₂ + 2 * (d : ℝ) * (3 : ℝ) ^ d * C₁) * (2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by gcongr
              _ = _ := by ring
          linarith
      _ ≤ C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
          2 * ((inducedEdges (Box d n)).card : ℝ) * (C₁ * (S : ℝ) ^ (-(1 / 2 : ℝ))) :=
        add_le_add_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)) _

end FkSlab
