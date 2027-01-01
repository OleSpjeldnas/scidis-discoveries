import PosetConvergence.Defs
import PosetConvergence.Isolation
import PosetConvergence.Martingale

open scoped BigOperators ENNReal
open MeasureTheory

namespace PosetConvergence

/-! ## Section 2: Slicing a Marked System by a Median

We prove the Slicing Lemma (equation (5) of `input/submission.md`):
for any `sys : MarkedSystem` and any sequence of rank intervals `[a m, b m]` in `B_m`
with `b m - a m + 1 = Θ(√m)`,
```
  liminf_{m → ∞} maxLubellInInterval m sys.Qs (a m) (b m) ≥ sys.r.
```
-/

/-! ### Part 1: Uniform shift CDF and median bounds (pure real analysis) -/

/-- CDF of the uniform distribution on `[-W, W]`. -/
noncomputable def unifCDF (W t : ℝ) : ℝ :=
  max 0 (min 1 ((t + W) / (2 * W)))

lemma unifCDF_nonneg (W t : ℝ) : 0 ≤ unifCDF W t := le_max_left _ _

lemma unifCDF_le_one (W t : ℝ) : unifCDF W t ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

lemma unifCDF_mono {W : ℝ} (hW : 0 < W) : Monotone (unifCDF W) := by
  intro s t hst
  refine max_le_max le_rfl (min_le_min le_rfl ?_)
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

lemma unifCDF_lipschitz {W : ℝ} (hW : 0 < W) (s t : ℝ) :
    |unifCDF W t - unifCDF W s| ≤ |t - s| / (2 * W) := by
  have h1 : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := by
    intro a b
    by_cases ha : a ≤ 1 <;> by_cases hb : b ≤ 1
    · rw [min_eq_right ha, min_eq_right hb]
    · rw [min_eq_right ha, min_eq_left (le_of_not_ge hb), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_left (le_of_not_ge ha), min_eq_right hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_left (le_of_not_ge ha), min_eq_left (le_of_not_ge hb), sub_self, abs_zero]
      exact abs_nonneg _
  have h2 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := by
    intro a b
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left (le_of_not_ge hb), sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left (le_of_not_ge ha), max_eq_right hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left (le_of_not_ge ha), max_eq_left (le_of_not_ge hb), sub_self, abs_zero]
      exact abs_nonneg _
  calc |unifCDF W t - unifCDF W s|
      ≤ |min 1 ((t + W) / (2 * W)) - min 1 ((s + W) / (2 * W))| := h2 _ _
    _ ≤ |(t + W) / (2 * W) - (s + W) / (2 * W)| := h1 _ _
    _ = |t - s| / (2 * W) := by
        rw [← sub_div, show (t + W) - (s + W) = t - s by ring, abs_div, abs_of_pos (by linarith : 0 < 2 * W)]

lemma unifCDF_eq_on_Icc {W t : ℝ} (hW : 0 < W) (h1 : -W ≤ t) (h2 : t ≤ W) :
    unifCDF W t = (t + W) / (2 * W) := by
  dsimp [unifCDF]
  have hlo : 0 ≤ (t + W) / (2 * W) := div_nonneg (by linarith) (by linarith)
  have hhi : (t + W) / (2 * W) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  rw [min_eq_right hhi, max_eq_right hlo]

lemma unifCDF_sub_eq_on_Icc {W s t : ℝ} (hW : 0 < W) (hs : -W ≤ s) (ht : t ≤ W) (hst : s ≤ t) :
    unifCDF W t - unifCDF W s = (t - s) / (2 * W) := by
  rw [unifCDF_eq_on_Icc hW (by linarith) ht, unifCDF_eq_on_Icc hW hs (by linarith)]
  ring

/-- Mixture CDF of `g(σ) + U` where `σ` is uniform on `Equiv.Perm (Fin m)` and `U ~ Unif[-W, W]`. -/
noncomputable def mixCDF {m : ℕ} (W : ℝ) (g : Equiv.Perm (Fin m) → ℝ) (t : ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin m), unifCDF W (t - g σ)) / (m.factorial : ℝ)

lemma mixCDF_nonneg {m : ℕ} (W : ℝ) (g : Equiv.Perm (Fin m) → ℝ) (t : ℝ) :
    0 ≤ mixCDF W g t :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => unifCDF_nonneg _ _)) (by positivity)

lemma mixCDF_le_one {m : ℕ} (W : ℝ) (g : Equiv.Perm (Fin m) → ℝ) (t : ℝ) :
    mixCDF W g t ≤ 1 := by
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [mixCDF, div_le_one hfac_pos]
  calc ∑ σ : Equiv.Perm (Fin m), unifCDF W (t - g σ)
      ≤ ∑ _σ : Equiv.Perm (Fin m), (1 : ℝ) := Finset.sum_le_sum (fun _ _ => unifCDF_le_one _ _)
    _ = (m.factorial : ℝ) := by simp [Fintype.card_perm, Fintype.card_fin]

lemma mixCDF_mono {m : ℕ} {W : ℝ} (hW : 0 < W) (g : Equiv.Perm (Fin m) → ℝ) :
    Monotone (mixCDF W g) := by
  intro s t hst
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun σ _ => unifCDF_mono hW (by linarith))

lemma mixCDF_lipschitz {m : ℕ} {W : ℝ} (hW : 0 < W) (g : Equiv.Perm (Fin m) → ℝ) (s t : ℝ) :
    |mixCDF W g t - mixCDF W g s| ≤ |t - s| / (2 * W) := by
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [mixCDF, mixCDF, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hfac_pos,
    div_le_iff₀ hfac_pos]
  calc |∑ σ : Equiv.Perm (Fin m), (unifCDF W (t - g σ) - unifCDF W (s - g σ))|
      ≤ ∑ σ : Equiv.Perm (Fin m), |unifCDF W (t - g σ) - unifCDF W (s - g σ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), |t - s| / (2 * W) := by
        refine Finset.sum_le_sum (fun σ _ => ?_)
        have := unifCDF_lipschitz hW (s - g σ) (t - g σ)
        simpa [sub_sub_sub_cancel_right] using this
    _ = |t - s| / (2 * W) * (m.factorial : ℝ) := by
        simp [Fintype.card_perm, Fintype.card_fin, mul_comm]

lemma mixCDF_continuous {m : ℕ} {W : ℝ} (hW : 0 < W) (g : Equiv.Perm (Fin m) → ℝ) :
    Continuous (mixCDF W g) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε * (2 * W), by positivity, fun s hs => ?_⟩
  rw [Real.dist_eq] at hs ⊢
  calc |mixCDF W g s - mixCDF W g t|
      ≤ |s - t| / (2 * W) := mixCDF_lipschitz hW g t s
    _ < (ε * (2 * W)) / (2 * W) := div_lt_div_of_pos_right hs (by positivity)
    _ = ε := mul_div_cancel_right₀ ε (by positivity)

lemma mixCDF_sub_ge_on_half {m : ℕ} {W δ : ℝ} (hW : 0 < W) (g : Equiv.Perm (Fin m) → ℝ)
    (hbad : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => W / 2 < |g σ|)).card : ℝ) /
      (m.factorial : ℝ) ≤ 2 * δ)
    {s t : ℝ} (hs : -W / 2 ≤ s) (ht : t ≤ W / 2) (hst : s ≤ t) :
    ((1 - 2 * δ) / (2 * W)) * (t - s) ≤ mixCDF W g t - mixCDF W g s := by
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  let good := Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => |g σ| ≤ W / 2)
  let bad := Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => W / 2 < |g σ|)
  have hpart : good.card + bad.card = m.factorial := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m)))) (fun σ => |g σ| ≤ W / 2)
    simp only [not_le, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at this
    exact this
  have hgood_frac : 1 - 2 * δ ≤ (good.card : ℝ) / (m.factorial : ℝ) := by
    have hsum : (good.card : ℝ) / (m.factorial : ℝ) + (bad.card : ℝ) / (m.factorial : ℝ) = 1 := by
      rw [← add_div, ← Nat.cast_add, hpart, div_self hfac_pos.ne']
    linarith
  have hsum_ge : (good.card : ℝ) * ((t - s) / (2 * W)) ≤
      ∑ σ : Equiv.Perm (Fin m), (unifCDF W (t - g σ) - unifCDF W (s - g σ)) := by
    calc (good.card : ℝ) * ((t - s) / (2 * W))
        = ∑ _σ ∈ good, (t - s) / (2 * W) := by simp
      _ = ∑ σ ∈ good, (unifCDF W (t - g σ) - unifCDF W (s - g σ)) := by
          refine Finset.sum_congr rfl (fun σ hσ => ?_)
          have hg := abs_le.mp (Finset.mem_filter.mp hσ).2
          have := unifCDF_sub_eq_on_Icc hW (s := s - g σ) (t := t - g σ)
            (by linarith) (by linarith) (by linarith)
          simpa [sub_sub_sub_cancel_right] using this.symm
      _ ≤ ∑ σ : Equiv.Perm (Fin m), (unifCDF W (t - g σ) - unifCDF W (s - g σ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun σ _ _ => sub_nonneg.mpr (unifCDF_mono hW (by linarith)))
  rw [mixCDF, mixCDF, ← sub_div, ← Finset.sum_sub_distrib]
  calc ((1 - 2 * δ) / (2 * W)) * (t - s)
      = (1 - 2 * δ) * ((t - s) / (2 * W)) := by ring
    _ ≤ ((good.card : ℝ) / (m.factorial : ℝ)) * ((t - s) / (2 * W)) :=
        mul_le_mul_of_nonneg_right hgood_frac (div_nonneg (by linarith) (by linarith))
    _ = ((good.card : ℝ) * ((t - s) / (2 * W))) / (m.factorial : ℝ) := by ring
    _ ≤ (∑ σ : Equiv.Perm (Fin m), (unifCDF W (t - g σ) - unifCDF W (s - g σ))) / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right hsum_ge hfac_pos.le

lemma mixCDF_zero_close_half {m : ℕ} {W : ℝ} (hW : 0 < W) (g : Equiv.Perm (Fin m) → ℝ) :
    |mixCDF W g 0 - 1 / 2| ≤
      ((∑ σ : Equiv.Perm (Fin m), |g σ|) / (m.factorial : ℝ)) / (2 * W) := by
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hhalf : (1 / 2 : ℝ) = (∑ _σ : Equiv.Perm (Fin m), unifCDF W 0) / (m.factorial : ℝ) := by
    have hu0 : unifCDF W 0 = 1 / 2 := by
      rw [unifCDF_eq_on_Icc hW (by linarith) (by linarith)]
      field_simp [hW.ne']; ring
    simp [hu0, Fintype.card_perm, Fintype.card_fin, hfac_pos.ne']
  rw [mixCDF, hhalf, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hfac_pos,
    div_le_iff₀ hfac_pos]
  calc |∑ σ : Equiv.Perm (Fin m), (unifCDF W (0 - g σ) - unifCDF W 0)|
      ≤ ∑ σ : Equiv.Perm (Fin m), |unifCDF W (0 - g σ) - unifCDF W 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin m), |g σ| / (2 * W) := by
        refine Finset.sum_le_sum (fun σ _ => ?_)
        have := unifCDF_lipschitz hW 0 (0 - g σ)
        simpa using this
    _ = ((∑ σ : Equiv.Perm (Fin m), |g σ|) / (m.factorial : ℝ)) / (2 * W) * (m.factorial : ℝ) := by
        rw [← Finset.sum_div]; field_simp [hfac_pos.ne']

/-- Unique median `θ ∈ (-W/4, W/4)` of `mixCDF W g` when `E|g| ≤ δ W` and `0 ≤ δ < 1/16`. -/
lemma exists_unique_mixCDF_median {m : ℕ} {W δ : ℝ} (hW : 0 < W)
    (hδ_nn : 0 ≤ δ) (hδ_lt : δ < 1 / 16)
    (g : Equiv.Perm (Fin m) → ℝ)
    (hmean : (∑ σ : Equiv.Perm (Fin m), |g σ|) / (m.factorial : ℝ) ≤ δ * W) :
    ∃ θ ∈ Set.Ioo (-W / 4) (W / 4), mixCDF W g θ = 1 / 2 := by
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hbad : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => W / 2 < |g σ|)).card : ℝ) /
      (m.factorial : ℝ) ≤ 2 * δ := by
    have hmarkov : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => W / 2 < |g σ|)).card : ℝ) * (W / 2) ≤
        ∑ σ : Equiv.Perm (Fin m), |g σ| := by
      calc ((Finset.univ.filter (fun σ => W / 2 < |g σ|)).card : ℝ) * (W / 2)
          = ∑ _σ ∈ Finset.univ.filter (fun σ => W / 2 < |g σ|), W / 2 := by simp
        _ ≤ ∑ σ ∈ Finset.univ.filter (fun σ => W / 2 < |g σ|), |g σ| :=
            Finset.sum_le_sum (fun σ hσ => (Finset.mem_filter.mp hσ).2.le)
        _ ≤ ∑ σ : Equiv.Perm (Fin m), |g σ| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    have h1 : ((Finset.univ.filter (fun σ => W / 2 < |g σ|)).card : ℝ) / (m.factorial : ℝ) * (W / 2) ≤ δ * W := by
      calc _ = (((Finset.univ.filter (fun σ => W / 2 < |g σ|)).card : ℝ) * (W / 2)) / (m.factorial : ℝ) := by ring
        _ ≤ (∑ σ : Equiv.Perm (Fin m), |g σ|) / (m.factorial : ℝ) :=
            div_le_div_of_nonneg_right hmarkov hfac_pos.le
        _ ≤ δ * W := hmean
    nlinarith
  have h0 : |mixCDF W g 0 - 1 / 2| ≤ δ / 2 := by
    calc |mixCDF W g 0 - 1 / 2|
        ≤ ((∑ σ, |g σ|) / (m.factorial : ℝ)) / (2 * W) := mixCDF_zero_close_half hW g
      _ ≤ (δ * W) / (2 * W) := div_le_div_of_nonneg_right hmean (by linarith)
      _ = δ / 2 := by field_simp [hW.ne']
  have hlo : mixCDF W g (-W / 4) < 1 / 2 := by
    have hsub := mixCDF_sub_ge_on_half hW g hbad (s := -W / 4) (t := 0)
      (by linarith) (by linarith) (by linarith)
    rw [abs_le] at h0
    have : (1 - 2 * δ) / 8 > δ / 2 := by linarith
    have heq : ((1 - 2 * δ) / (2 * W)) * (0 - -W / 4) = (1 - 2 * δ) / 8 := by
      field_simp [hW.ne']; ring
    linarith
  have hhi : 1 / 2 < mixCDF W g (W / 4) := by
    have hsub := mixCDF_sub_ge_on_half hW g hbad (s := 0) (t := W / 4)
      (by linarith) (by linarith) (by linarith)
    rw [abs_le] at h0
    have : (1 - 2 * δ) / 8 > δ / 2 := by linarith
    have heq : ((1 - 2 * δ) / (2 * W)) * (W / 4 - 0) = (1 - 2 * δ) / 8 := by
      field_simp [hW.ne']; ring
    linarith
  have hcont : ContinuousOn (mixCDF W g) (Set.Icc (-W / 4) (W / 4)) :=
    (mixCDF_continuous hW g).continuousOn
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (mixCDF W g (-W / 4)) (mixCDF W g (W / 4)) := ⟨hlo.le, hhi.le⟩
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc (by linarith : -W / 4 ≤ W / 4) hcont hmem
  refine ⟨θ, ⟨?_, ?_⟩, hθ_eq⟩
  · exact lt_of_le_of_ne hθ_mem.1 (fun heq => by rw [← heq] at hθ_eq; linarith)
  · exact lt_of_le_of_ne hθ_mem.2 (fun heq => by rw [heq] at hθ_eq; linarith)

/-! ### Part 2: Deterministic median properties for `N = 2k + 1` reals -/

/-- Index `i` is a median of `x : Fin (2 * k + 1) → ℝ`. -/
def isMedianIdx (k : ℕ) (x : Fin (2 * k + 1) → ℝ) (i : Fin (2 * k + 1)) : Prop :=
  (Finset.univ.filter (fun j => x j < x i)).card ≤ k ∧
  (Finset.univ.filter (fun j => x i < x j)).card ≤ k

lemma exists_unique_medianIdx (k : ℕ) (x : Fin (2 * k + 1) → ℝ) (hinj : Function.Injective x) :
    ∃! i : Fin (2 * k + 1), isMedianIdx k x i ∧
      (Finset.univ.filter (fun j => x j < x i)).card = k := by
  let S : Finset ℝ := Finset.univ.image x
  have hScard : S.card = 2 * k + 1 := by
    rw [Finset.card_image_of_injective _ hinj]; simp
  let e : Fin (2 * k + 1) ↪o ℝ := S.orderEmbOfFin hScard
  have hmem : e ⟨k, by omega⟩ ∈ S := S.orderEmbOfFin_mem hScard ⟨k, by omega⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hmem
  have hbelow_eq : (Finset.univ.filter (fun j => x j < x i₀)).card = k := by
    rw [hi₀]
    have hrange_S : ∀ r ∈ S, ∃ idx : Fin (2 * k + 1), e idx = r := fun r hr => by
      have : r ∈ Set.range e := (S.range_orderEmbOfFin hScard).symm ▸ hr
      exact this
    let idxOf (j : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
      Classical.choose (hrange_S (x j) (Finset.mem_image_of_mem x (Finset.mem_univ j)))
    have hidx_spec : ∀ j, e (idxOf j) = x j :=
      fun j => Classical.choose_spec (hrange_S (x j) (Finset.mem_image_of_mem x (Finset.mem_univ j)))
    refine Finset.card_bij (fun j _ => (idxOf j).val) ?_ ?_ ?_ |>.trans (Finset.card_range k)
    · intro j hj
      rw [Finset.mem_range]
      have hlt : e (idxOf j) < e ⟨k, by omega⟩ := (hidx_spec j).symm ▸ (Finset.mem_filter.mp hj).2
      exact Fin.mk_lt_mk.mp (e.strictMono.lt_iff_lt.mp hlt)
    · intro j₁ _ j₂ _ heq
      exact hinj (by rw [← hidx_spec j₁, ← hidx_spec j₂, Fin.ext heq])
    · intro t ht
      have htk : t < k := Finset.mem_range.mp ht
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hScard ⟨t, by omega⟩)
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hj]; exact e.strictMono (Fin.mk_lt_mk.mpr htk)
      · exact congrArg Fin.val (e.injective (show e (idxOf j) = e ⟨t, by omega⟩ by rw [hidx_spec j, hj]))
  have habove_eq : (Finset.univ.filter (fun j => x i₀ < x j)).card = k := by
    have hsplit : (Finset.univ.filter (fun j => x j < x i₀)).card +
        (Finset.univ.filter (fun j => x j = x i₀)).card +
        (Finset.univ.filter (fun j => x i₀ < x j)).card = 2 * k + 1 := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * k + 1)))) (fun j => x j < x i₀)
      have h2 := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter (fun j => ¬ x j < x i₀)) (fun j => x j = x i₀)
      simp only [Finset.filter_filter, Finset.card_univ, Fintype.card_fin] at h1 h2
      have heq1 : Finset.univ.filter (fun j => ¬ x j < x i₀ ∧ x j = x i₀) =
          Finset.univ.filter (fun j => x j = x i₀) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun h => ⟨by rw [h]; exact lt_irrefl _, h⟩⟩
      have heq2 : Finset.univ.filter (fun j => ¬ x j < x i₀ ∧ ¬ x j = x i₀) =
          Finset.univ.filter (fun j => x i₀ < x j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2),
          fun h => ⟨not_lt.mpr h.le, h.ne'⟩⟩
      rw [heq1, heq2] at h2
      omega
    have heq_card : (Finset.univ.filter (fun j => x j = x i₀)).card = 1 := by
      have : Finset.univ.filter (fun j => x j = x i₀) = {i₀} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hinj h, fun h => h ▸ rfl⟩
      rw [this]; simp
    omega
  refine ⟨i₀, ⟨⟨hbelow_eq.le, habove_eq.le⟩, hbelow_eq⟩, ?_⟩
  rintro i ⟨⟨hb, ha⟩, _⟩
  by_contra hne
  rcases lt_or_gt_of_ne (fun heq => hne (hinj heq)) with hlt | hgt
  · have hsub : insert i₀ (Finset.univ.filter (fun j => x i₀ < x j)) ⊆
        Finset.univ.filter (fun j => x i < x j) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with rfl | hj
      · exact hlt
      · exact lt_trans hlt hj
    have hnot : i₀ ∉ Finset.univ.filter (fun j => x i₀ < x j) := by simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, habove_eq] at hcard
    omega
  · have hsub : insert i₀ (Finset.univ.filter (fun j => x j < x i₀)) ⊆
        Finset.univ.filter (fun j => x j < x i) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with rfl | hj
      · exact hgt
      · exact lt_trans hj hgt
    have hnot : i₀ ∉ Finset.univ.filter (fun j => x j < x i₀) := by simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, hbelow_eq] at hcard
    omega

lemma median_lt_implies_many_lt {k : ℕ} {x : Fin (2 * k + 1) → ℝ} {i : Fin (2 * k + 1)}
    (hm : isMedianIdx k x i) {α : ℝ} (hα : x i < α) :
    k + 1 ≤ (Finset.univ.filter (fun j => x j < α)).card := by
  have hsub : insert i (Finset.univ.filter (fun j => x j < x i)) ⊆
      Finset.univ.filter (fun j => x j < α) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hj
    · exact hα
    · exact lt_trans hj hα
  have hsub2 : insert i (Finset.univ.filter (fun j => x i < x j)) ⊆
      Finset.univ.filter (fun j => x i ≤ x j) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hj
    · exact le_rfl
    · exact hj.le
  -- Use `(univ.filter (x j < α)).card ≥ (univ.filter (x j ≤ x i)).card = (2k+1) - (univ.filter (x i < x j)).card ≥ k + 1`.
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * k + 1)))) (fun j => x i < x j)
  simp only [not_lt, Finset.card_univ, Fintype.card_fin] at hcomp
  have hle_sub : Finset.univ.filter (fun j => x j ≤ x i) ⊆
      Finset.univ.filter (fun j => x j < α) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_of_le_of_lt hj hα
  have hle_c := Finset.card_le_card hle_sub
  have hcard_eq : (Finset.univ.filter (fun j => ¬ x i < x j)).card =
      (Finset.univ.filter (fun j => x j ≤ x i)).card :=
    congrArg Finset.card (by ext j; simp [not_lt])
  have h2 : (Finset.univ.filter (fun j => x i < x j)).card ≤ k := hm.2
  have hsum : (Finset.univ.filter (fun j => x i < x j)).card +
      (Finset.univ.filter (fun j => x j ≤ x i)).card = 2 * k + 1 := by
    rw [← hcard_eq]; simpa [Finset.card_univ] using hcomp
  omega

lemma median_gt_implies_few_le {k : ℕ} {x : Fin (2 * k + 1) → ℝ} {i : Fin (2 * k + 1)}
    (hm : isMedianIdx k x i) {β : ℝ} (hβ : β < x i) :
    (Finset.univ.filter (fun j => x j ≤ β)).card ≤ k := by
  have hsub : Finset.univ.filter (fun j => x j ≤ β) ⊆
      Finset.univ.filter (fun j => x j < x i) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_of_le_of_lt hj hβ
  exact (Finset.card_le_card hsub).trans hm.1

/-! ### Part 3: Uniform shift probability measure on `[-W, W]` -/

/-- Uniform probability measure on `[-W, W]`. -/
noncomputable def unifShiftMeasure (W : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2 * W))⁻¹ • (volume.restrict (Set.Icc (-W) W))

instance instIsProbabilityMeasure_unifShift {W : ℝ} [Fact (0 < W)] :
    IsProbabilityMeasure (unifShiftMeasure W) where
  measure_univ := by
    have hW : 0 < W := Fact.out
    simp only [unifShiftMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Icc]
    have hlen : W - -W = 2 * W := by ring
    rw [hlen]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top
  -- `ENNReal.ofReal (2 * W) ≠ 0` and `≠ ⊤` follow directly from `hW`.

lemma unifShiftMeasure_Iic {W : ℝ} (hW : 0 < W) (t : ℝ) :
    ((unifShiftMeasure W) (Set.Iic t)).toReal = unifCDF W t := by
  simp only [unifShiftMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic t ∩ Set.Icc (-W) W = Set.Icc (-W) (min W t) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
    tauto
  rw [hinter, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * W),
    ENNReal.toReal_ofReal' ]
  dsimp [unifCDF]
  by_cases h1 : t < -W
  · rw [min_eq_right (by linarith : t ≤ W), max_eq_right (by linarith : t - -W ≤ 0),
      mul_zero, min_eq_right (by rw [div_le_one (by linarith)]; linarith),
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  · by_cases h2 : W < t
    · rw [min_eq_left h2.le, max_eq_left (by linarith : 0 ≤ W - -W),
        show W - -W = 2 * W by ring, inv_mul_cancel₀ (by linarith : 2 * W ≠ 0),
        min_eq_left (by rw [one_le_div (by linarith)]; linarith), max_eq_right (by norm_num)]
    · push Not at h1 h2
      rw [min_eq_right h2, max_eq_left (by linarith : 0 ≤ t - -W),
        show t - -W = t + W by ring, inv_mul_eq_div,
        min_eq_right (by rw [div_le_one (by linarith)]; linarith),
        max_eq_right (div_nonneg (by linarith) (by linarith))]

lemma unifShiftMeasure_Icc_le {W : ℝ} (hW : 0 < W) (a b : ℝ) (hab : a ≤ b) :
    ((unifShiftMeasure W) (Set.Icc a b)).toReal ≤ (b - a) / (2 * W) := by
  simp only [unifShiftMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Icc]
  have hsub : Set.Icc a b ∩ Set.Icc (-W) W ⊆ Set.Icc a b := Set.inter_subset_left
  have hvol : volume (Set.Icc a b ∩ Set.Icc (-W) W) ≤ volume (Set.Icc a b) :=
    measure_mono hsub
  have hmul : (ENNReal.ofReal (2 * W))⁻¹ * volume (Set.Icc a b ∩ Set.Icc (-W) W) ≤
      (ENNReal.ofReal (2 * W))⁻¹ * ENNReal.ofReal (b - a) := by
    rw [← Real.volume_Icc]
    exact mul_le_mul_right hvol _
  have hne : (ENNReal.ofReal (2 * W))⁻¹ * ENNReal.ofReal (b - a) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity)) ENNReal.ofReal_ne_top
  calc ((ENNReal.ofReal (2 * W))⁻¹ * volume (Set.Icc a b ∩ Set.Icc (-W) W)).toReal
      ≤ ((ENNReal.ofReal (2 * W))⁻¹ * ENNReal.ofReal (b - a)).toReal := ENNReal.toReal_mono hne hmul
    _ = (b - a) / (2 * W) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * W),
          ENNReal.toReal_ofReal (by linarith : 0 ≤ b - a), inv_mul_eq_div]

/-- Weighted Fubini lemma for the retained-mark lower bound (no Radon-Nikodym needed!).
For any `B ⊆ [-W/2, W/2]` measurable,
```
  E_{σ, U} [ m(σ) * 1_{g(σ) + U ∈ B} ] ≥ (r' - 2 * L * δ) * P_{σ, U} [ g(σ) + U ∈ B ].
```
-/
lemma retained_marks_set_lower_bound {m : ℕ} {W δ L : ℝ} (hW : 0 < W)
    (g : Equiv.Perm (Fin m) → ℝ)
    (mk : Equiv.Perm (Fin m) → ℝ)
    (hmk_nn : ∀ σ, 0 ≤ mk σ) (hmk_le : ∀ σ, mk σ ≤ L)
    (hbad : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => W / 2 < |g σ|)).card : ℝ) /
      (m.factorial : ℝ) ≤ 2 * δ)
    (B : Set ℝ) (hBm : MeasurableSet B) (hBsub : B ⊆ Set.Icc (-W / 2) (W / 2)) :
    let r' : ℝ := (∑ σ : Equiv.Perm (Fin m), mk σ) / (m.factorial : ℝ)
    (r' - 2 * L * δ) *
      ((∑ σ : Equiv.Perm (Fin m), ((unifShiftMeasure W) ((fun u => g σ + u) ⁻¹' B)).toReal) /
        (m.factorial : ℝ))
    ≤ (∑ σ : Equiv.Perm (Fin m),
        mk σ * ((unifShiftMeasure W) ((fun u => g σ + u) ⁻¹' B)).toReal) /
        (m.factorial : ℝ) := by
  intro r'
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  by_cases hr_neg : r' - 2 * L * δ ≤ 0
  · refine le_trans ?_ (div_nonneg (Finset.sum_nonneg (fun σ _ =>
      mul_nonneg (hmk_nn σ) ENNReal.toReal_nonneg)) hfac_pos.le)
    exact mul_nonpos_of_nonpos_of_nonneg hr_neg
      (div_nonneg (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) hfac_pos.le)
  · push Not at hr_neg
    have hL_nn : 0 ≤ L := by
      have : 0 ≤ mk 1 := hmk_nn 1
      linarith [hmk_le 1]
    -- Translate each preimage into an integral over `t ∈ B` of `1_{|t - g σ| ≤ W}`.
    have hpreim_eq : ∀ σ : Equiv.Perm (Fin m),
        ((unifShiftMeasure W) ((fun u => g σ + u) ⁻¹' B)).toReal =
        (volume.real (B ∩ Set.Icc (g σ - W) (g σ + W))) / (2 * W) := by
      intro σ
      have hm_pre : MeasurableSet ((fun u : ℝ => g σ + u) ⁻¹' B) :=
        (measurable_const_add (g σ)) hBm
      simp only [unifShiftMeasure, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply hm_pre]
      have htrans : (fun u : ℝ => g σ + u) ⁻¹' B ∩ Set.Icc (-W) W =
          (fun t : ℝ => t - g σ) '' (B ∩ Set.Icc (g σ - W) (g σ + W)) := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_image]
        constructor
        · rintro ⟨hB, h1, h2⟩
          exact ⟨g σ + u, ⟨hB, by linarith, by linarith⟩, by ring⟩
        · rintro ⟨t, ⟨hB, h1, h2⟩, rfl⟩
          exact ⟨by simpa using hB, by linarith, by linarith⟩
      rw [htrans]
      have hvol_eq : volume ((fun t : ℝ => t - g σ) '' (B ∩ Set.Icc (g σ - W) (g σ + W))) =
          volume (B ∩ Set.Icc (g σ - W) (g σ + W)) := by
        have him : (fun t : ℝ => t - g σ) '' (B ∩ Set.Icc (g σ - W) (g σ + W)) =
            (· + g σ) ⁻¹' (B ∩ Set.Icc (g σ - W) (g σ + W)) := by
          ext u; simp only [Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨t, ht, rfl⟩; simpa using ht
          · intro hu; exact ⟨u + g σ, hu, by ring⟩
        rw [him]
        exact measure_preimage_add_right volume (g σ) _
      rw [hvol_eq, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * W), inv_mul_eq_div]
      rfl
    -- Upper bound probability by `volume.real B / (2W)`.
    have hprob_le : (∑ σ : Equiv.Perm (Fin m),
        ((unifShiftMeasure W) ((fun u => g σ + u) ⁻¹' B)).toReal) / (m.factorial : ℝ) ≤
        volume.real B / (2 * W) := by
      have hle_each : ∀ σ, ((unifShiftMeasure W) ((fun u => g σ + u) ⁻¹' B)).toReal ≤
          volume.real B / (2 * W) := by
        intro σ; rw [hpreim_eq σ]
        apply div_le_div_of_nonneg_right _ (by linarith)
        exact measureReal_mono Set.inter_subset_left
          (measure_ne_top_of_subset hBsub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      calc (∑ σ : Equiv.Perm (Fin m), ((unifShiftMeasure W) ((fun u => g σ + u) ⁻¹' B)).toReal) /
            (m.factorial : ℝ)
          ≤ (∑ _σ : Equiv.Perm (Fin m), volume.real B / (2 * W)) / (m.factorial : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum (fun σ _ => hle_each σ)) hfac_pos.le
        _ = volume.real B / (2 * W) := by
            simp [Fintype.card_perm, Fintype.card_fin, hfac_pos.ne']
    -- Lower bound retained marks by `(r' - 2 L δ) * volume.real B / (2W)`.
    have hmk_ge : (r' - 2 * L * δ) * (volume.real B / (2 * W)) ≤
        (∑ σ : Equiv.Perm (Fin m),
          mk σ * ((unifShiftMeasure W) ((fun u => g σ + u) ⁻¹' B)).toReal) / (m.factorial : ℝ) := by
      let good := Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => |g σ| ≤ W / 2)
      let bad := Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => W / 2 < |g σ|)
      have hgood_sum : r' - 2 * L * δ ≤ (∑ σ ∈ good, mk σ) / (m.factorial : ℝ) := by
        have hsplit : (∑ σ ∈ good, mk σ) + (∑ σ ∈ bad, mk σ) = ∑ σ : Equiv.Perm (Fin m), mk σ := by
          have := Finset.sum_filter_add_sum_filter_not
            (s := (Finset.univ : Finset (Equiv.Perm (Fin m)))) (fun σ => |g σ| ≤ W / 2) mk
          simpa [good, bad, not_le] using this
        have hbad_sum : (∑ σ ∈ bad, mk σ) / (m.factorial : ℝ) ≤ 2 * L * δ := by
          calc (∑ σ ∈ bad, mk σ) / (m.factorial : ℝ)
              ≤ (∑ _σ ∈ bad, L) / (m.factorial : ℝ) :=
                div_le_div_of_nonneg_right (Finset.sum_le_sum (fun σ _ => hmk_le σ)) hfac_pos.le
            _ = L * ((bad.card : ℝ) / (m.factorial : ℝ)) := by simp; ring
            _ ≤ L * (2 * δ) := mul_le_mul_of_nonneg_left hbad hL_nn
            _ = 2 * L * δ := by ring
        have : (∑ σ ∈ good, mk σ) / (m.factorial : ℝ) = r' - (∑ σ ∈ bad, mk σ) / (m.factorial : ℝ) := by
          dsimp [r']; rw [← sub_div, ← hsplit]; ring
        linarith
      have hgood_B : ∀ σ ∈ good, B ⊆ Set.Icc (g σ - W) (g σ + W) := by
        intro σ hσ t ht
        have hg := abs_le.mp (Finset.mem_filter.mp hσ).2
        have htb := hBsub ht
        exact ⟨by linarith [hg.1, hg.2, htb.1, htb.2], by linarith [hg.1, hg.2, htb.1, htb.2]⟩
      calc (r' - 2 * L * δ) * (volume.real B / (2 * W))
          ≤ ((∑ σ ∈ good, mk σ) / (m.factorial : ℝ)) * (volume.real B / (2 * W)) :=
            mul_le_mul_of_nonneg_right hgood_sum (div_nonneg ENNReal.toReal_nonneg (by linarith))
        _ = (∑ σ ∈ good, mk σ * (volume.real B / (2 * W))) / (m.factorial : ℝ) := by
            rw [div_mul_eq_mul_div, Finset.sum_mul]
        _ = (∑ σ ∈ good, mk σ * ((unifShiftMeasure W) ((fun u => g σ + u) ⁻¹' B)).toReal) /
            (m.factorial : ℝ) := by
            congr 1; refine Finset.sum_congr rfl (fun σ hσ => ?_)
            rw [hpreim_eq σ, Set.inter_eq_left.mpr (hgood_B σ hσ)]
        _ ≤ (∑ σ : Equiv.Perm (Fin m), mk σ * ((unifShiftMeasure W) ((fun u => g σ + u) ⁻¹' B)).toReal) /
            (m.factorial : ℝ) :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun σ _ _ => mul_nonneg (hmk_nn σ) ENNReal.toReal_nonneg)) hfac_pos.le
    exact (mul_le_mul_of_nonneg_left hprob_le hr_neg.le).trans hmk_ge

end PosetConvergence
