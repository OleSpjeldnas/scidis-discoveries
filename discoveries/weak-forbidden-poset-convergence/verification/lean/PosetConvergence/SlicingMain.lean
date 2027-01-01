import PosetConvergence.Slicing

open scoped BigOperators ENNReal
open MeasureTheory

namespace PosetConvergence

/-! ## Section 2 (continued): Probabilistic bounds and proof of the Slicing Lemma -/

/-! ### Continuous order-statistic bounds `kthLo` and `kthHi` -/

/-- The `k`-th smallest value of `y : Fin (2 * k) → ℝ` (for `k ≥ 1`),
defined as `min_{|S| = k} max_{j ∈ S} y j`. Trivially continuous (hence measurable)! -/
noncomputable def kthLo {k : ℕ} (hk : 1 ≤ k) (y : Fin (2 * k) → ℝ) : ℝ :=
  ((Finset.powersetCard k (Finset.univ : Finset (Fin (2 * k)))).attach).inf'
    (by
      have hne : (Finset.powersetCard k (Finset.univ : Finset (Fin (2 * k)))).Nonempty :=
        Finset.powersetCard_nonempty.mpr (by simp; omega)
      exact hne.attach)
    (fun S => S.val.sup' (Finset.card_pos.mp (by
      rw [(Finset.mem_powersetCard.mp S.property).2]; omega)) y)

/-- The `(k + 1)`-st smallest value of `y : Fin (2 * k) → ℝ` (for `k ≥ 1`),
defined as `max_{|S| = k} min_{j ∈ S} y j`. Trivially continuous (hence measurable)! -/
noncomputable def kthHi {k : ℕ} (hk : 1 ≤ k) (y : Fin (2 * k) → ℝ) : ℝ :=
  ((Finset.powersetCard k (Finset.univ : Finset (Fin (2 * k)))).attach).sup'
    (by
      have hne : (Finset.powersetCard k (Finset.univ : Finset (Fin (2 * k)))).Nonempty :=
        Finset.powersetCard_nonempty.mpr (by simp; omega)
      exact hne.attach)
    (fun S => S.val.inf' (Finset.card_pos.mp (by
      rw [(Finset.mem_powersetCard.mp S.property).2]; omega)) y)

lemma continuous_kthLo {k : ℕ} (hk : 1 ≤ k) : Continuous (kthLo hk) := by
  unfold kthLo
  refine Continuous.finset_inf'_apply _ (fun S _ => ?_)
  exact Continuous.finset_sup'_apply _ (fun j _ => continuous_apply j)

lemma continuous_kthHi {k : ℕ} (hk : 1 ≤ k) : Continuous (kthHi hk) := by
  unfold kthHi
  refine Continuous.finset_sup'_apply _ (fun S _ => ?_)
  exact Continuous.finset_inf'_apply _ (fun j _ => continuous_apply j)

/-- Key deterministic characterization: if `i` is a median of `x : Fin (2*k+1) → ℝ`
and `y = x ∘ i.succAbove`, then `kthLo y ≤ x i ≤ kthHi y`, and every `j ≠ i` with
`x j < x i` satisfies `x j ≤ kthLo y`, and every `j ≠ i` with `x i < x j` satisfies
`kthHi y ≤ x j`! -/
lemma median_between_kthLo_kthHi {k : ℕ} (hk : 1 ≤ k) (x : Fin (2 * k + 1) → ℝ)
    (i : Fin (2 * k + 1)) (hm : isMedianIdx k x i)
    (hbelow_eq : (Finset.univ.filter (fun j => x j < x i)).card = k)
    (habove_eq : (Finset.univ.filter (fun j => x i < x j)).card = k) :
    let y : Fin (2 * k) → ℝ := x ∘ i.succAbove
    kthLo hk y ≤ x i ∧ x i ≤ kthHi hk y ∧
    (∀ j : Fin (2 * k + 1), j ≠ i → x j < x i → x j ≤ kthLo hk y) ∧
    (∀ j : Fin (2 * k + 1), j ≠ i → x i < x j → kthHi hk y ≤ x j) := by
  intro y
  let S_lo : Finset (Fin (2 * k)) := Finset.univ.filter (fun r => y r < x i)
  let S_hi : Finset (Fin (2 * k)) := Finset.univ.filter (fun r => x i < y r)
  have hS_lo_card : S_lo.card = k := by
    refine (Finset.card_bij (s := S_lo) (t := Finset.univ.filter (fun j => x j < x i))
      (fun r _ => i.succAbove r) ?_ ?_ ?_).trans hbelow_eq
    · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    · intro r₁ _ r₂ _ h; exact Fin.succAbove_right_injective h
    · intro j hj
      have hne : j ≠ i := fun heq => by
        rw [heq] at hj; exact lt_irrefl _ (Finset.mem_filter.mp hj).2
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
  have hS_hi_card : S_hi.card = k := by
    refine (Finset.card_bij (s := S_hi) (t := Finset.univ.filter (fun j => x i < x j))
      (fun r _ => i.succAbove r) ?_ ?_ ?_).trans habove_eq
    · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    · intro r₁ _ r₂ _ h; exact Fin.succAbove_right_injective h
    · intro j hj
      have hne : j ≠ i := fun heq => by
        rw [heq] at hj; exact lt_irrefl _ (Finset.mem_filter.mp hj).2
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
  have hS_lo_mem : S_lo ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (2 * k))) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_lo_card⟩
  have hS_hi_mem : S_hi ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (2 * k))) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_hi_card⟩
  -- For any `S` of card `k`, `sup' S y ≥ x j`? Wait: if `r ∈ S_lo`, `y r ≤ max S_lo`.
  -- Actually, ANY `S` of card `k` satisfies: `S_lo = S` OR `S` contains some `r ∉ S_lo`,
  -- in which case `y r ≥ x i > y r'` for every `r' ∈ S_lo`!
  have hlo_sup_eq : ∀ S : Finset (Fin (2 * k)), ∀ hSc : S.card = k,
      (S_lo.sup' (Finset.card_pos.mp (hS_lo_card.symm ▸ hk)) y) ≤
      (S.sup' (Finset.card_pos.mp (hSc.symm ▸ hk)) y) := by
    intro S hSc
    by_cases hsub : S ⊆ S_lo
    · have heq : S = S_lo := Finset.eq_of_subset_of_card_le hsub (by rw [hSc, hS_lo_card])
      subst heq; rfl
    · obtain ⟨r, hrS, hrnot⟩ := Finset.not_subset.mp hsub
      have hrge : x i ≤ y r := le_of_not_gt (by simpa [S_lo] using hrnot)
      have hsup_lo : S_lo.sup' (Finset.card_pos.mp (hS_lo_card.symm ▸ hk)) y ≤ x i :=
        Finset.sup'_le _ _ (fun r' hr' => (Finset.mem_filter.mp hr').2.le)
      exact hsup_lo.trans (hrge.trans (Finset.le_sup' y hrS))
  have hhi_inf_le : ∀ S : Finset (Fin (2 * k)), ∀ hSc : S.card = k,
      (S.inf' (Finset.card_pos.mp (hSc.symm ▸ hk)) y) ≤
      (S_hi.inf' (Finset.card_pos.mp (hS_hi_card.symm ▸ hk)) y) := by
    intro S hSc
    by_cases hsub : S ⊆ S_hi
    · have heq : S = S_hi := Finset.eq_of_subset_of_card_le hsub (by rw [hSc, hS_hi_card])
      subst heq; rfl
    · obtain ⟨r, hrS, hrnot⟩ := Finset.not_subset.mp hsub
      have hrle : y r ≤ x i := le_of_not_gt (by simpa [S_hi] using hrnot)
      have hinf_hi : x i ≤ S_hi.inf' (Finset.card_pos.mp (hS_hi_card.symm ▸ hk)) y :=
        Finset.le_inf' _ _ (fun r' hr' => (Finset.mem_filter.mp hr').2.le)
      exact (Finset.inf'_le y hrS).trans (hrle.trans hinf_hi)
  have hlo_eq : kthLo hk y = S_lo.sup' (Finset.card_pos.mp (hS_lo_card.symm ▸ hk)) y := by
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_attach _ ⟨S_lo, hS_lo_mem⟩)
    · exact Finset.le_inf' _ _ (fun S _ => hlo_sup_eq S.val (Finset.mem_powersetCard.mp S.property).2)
  have hhi_eq : kthHi hk y = S_hi.inf' (Finset.card_pos.mp (hS_hi_card.symm ▸ hk)) y := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun S _ => hhi_inf_le S.val (Finset.mem_powersetCard.mp S.property).2)
    · exact Finset.le_sup' (s := (Finset.powersetCard k Finset.univ).attach)
        (f := fun S => S.val.inf' (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp S.property).2]; omega)) y)
        (Finset.mem_attach _ ⟨S_hi, hS_hi_mem⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlo_eq]; exact Finset.sup'_le _ _ (fun r hr => (Finset.mem_filter.mp hr).2.le)
  · rw [hhi_eq]; exact Finset.le_inf' _ _ (fun r hr => (Finset.mem_filter.mp hr).2.le)
  · intro j hne hlt
    rw [hlo_eq]
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
    exact Finset.le_sup' y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  · intro j hne hgt
    rw [hhi_eq]
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
    exact Finset.inf'_le y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)

lemma median_isolation_fail_implies_mem_kth {k : ℕ} (hk : 1 ≤ k) (x : Fin (2 * k + 1) → ℝ)
    (hinj : Function.Injective x) (i : Fin (2 * k + 1)) (hm : isMedianIdx k x i)
    (hbelow_eq : (Finset.univ.filter (fun j => x j < x i)).card = k)
    (habove_eq : (Finset.univ.filter (fun j => x i < x j)).card = k)
    (Δ : ℝ) (hfail : ∃ j : Fin (2 * k + 1), j ≠ i ∧ |x j - x i| ≤ Δ) :
    let y : Fin (2 * k) → ℝ := x ∘ i.succAbove
    x i ∈ Set.Icc (kthLo hk y) (kthLo hk y + Δ) ∪
          Set.Icc (kthHi hk y - Δ) (kthHi hk y) := by
  intro y
  obtain ⟨hlo_le, hle_hi, hbelow, habove⟩ :=
    median_between_kthLo_kthHi hk x i hm hbelow_eq habove_eq
  obtain ⟨j, hne, hdist⟩ := hfail
  rcases lt_or_gt_of_ne (fun heq => hne (hinj heq)) with hlt | hgt
  · left
    have hjl : x j ≤ kthLo hk y := hbelow j hne hlt
    rw [abs_of_neg (by linarith)] at hdist
    exact ⟨hlo_le, by linarith⟩
  · right
    have hjh : kthHi hk y ≤ x j := habove j hne hgt
    rw [abs_of_pos (by linarith)] at hdist
    exact ⟨by linarith, hle_hi⟩

/-! ### Product measure over `N = 2k + 1` i.i.d. uniform shifts -/

/-- Product measure of `N` independent uniform shifts on `[-W, W]`. -/
noncomputable def piUnifShift (N : ℕ) (W : ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ : Fin N => unifShiftMeasure W)

instance instIsProbabilityMeasure_piUnifShift (N : ℕ) (W : ℝ) [Fact (0 < W)] :
    IsProbabilityMeasure (piUnifShift N W) := by
  unfold piUnifShift
  infer_instance

/-- The shifted height vector `H_i = g(σ_i) + u_i`. -/
def shiftedVec {m N : ℕ} (g : Equiv.Perm (Fin m) → ℝ)
    (σ : Fin N → Equiv.Perm (Fin m)) (u : Fin N → ℝ) : Fin N → ℝ :=
  fun i => g (σ i) + u i

/-- Probability of an event `E(σ, u)` under `N` i.i.d. copies of `(Unif(Perm m), Unif[-W, W])`. -/
noncomputable def probPair (m N : ℕ) (W : ℝ)
    (E : (Fin N → Equiv.Perm (Fin m)) → (Fin N → ℝ) → Prop) : ℝ :=
  (∑ σ : Fin N → Equiv.Perm (Fin m),
    ((piUnifShift N W) {u | E σ u}).toReal) / ((m.factorial : ℝ) ^ N)

lemma probPair_nonneg (m N : ℕ) (W : ℝ) (E) : 0 ≤ probPair m N W E :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) (by positivity)

lemma probPair_mono (m N : ℕ) (W : ℝ) [Fact (0 < W)]
    {E₁ E₂ : (Fin N → Equiv.Perm (Fin m)) → (Fin N → ℝ) → Prop}
    (h : ∀ σ u, E₁ σ u → E₂ σ u) :
    probPair m N W E₁ ≤ probPair m N W E₂ := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum (fun σ _ => ?_)
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun u hu => h σ u hu))

/-- Union bound on `probPair`. -/
lemma probPair_union_le (m N : ℕ) (W : ℝ) [Fact (0 < W)]
    (E₁ E₂ : (Fin N → Equiv.Perm (Fin m)) → (Fin N → ℝ) → Prop) :
    probPair m N W (fun σ u => E₁ σ u ∨ E₂ σ u) ≤ probPair m N W E₁ + probPair m N W E₂ := by
  rw [probPair, probPair, probPair, ← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum (fun σ _ => ?_)
  have hle : (piUnifShift N W) {u | E₁ σ u ∨ E₂ σ u} ≤
      (piUnifShift N W) {u | E₁ σ u} + (piUnifShift N W) {u | E₂ σ u} :=
    measure_union_le (μ := piUnifShift N W) {u | E₁ σ u} {u | E₂ σ u}
  calc ((piUnifShift N W) {u | E₁ σ u ∨ E₂ σ u}).toReal
      ≤ ((piUnifShift N W) {u | E₁ σ u} + (piUnifShift N W) {u | E₂ σ u}).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
    _ = ((piUnifShift N W) {u | E₁ σ u}).toReal + ((piUnifShift N W) {u | E₂ σ u}).toReal :=
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)

/-- Zero probability of ties among `N` shifted values `g(σ_i) + u_i`. -/
lemma probPair_ties_eq_zero (m N : ℕ) (W : ℝ) (hW : 0 < W)
    (g : Equiv.Perm (Fin m) → ℝ) :
    letI : Fact (0 < W) := ⟨hW⟩
    probPair m N W (fun σ u => ¬ Function.Injective (shiftedVec g σ u)) = 0 := by
  letI : Fact (0 < W) := ⟨hW⟩
  have hzero_σ : ∀ σ : Fin N → Equiv.Perm (Fin m),
      (piUnifShift N W) {u | ¬ Function.Injective (shiftedVec g σ u)} = 0 := by
    intro σ
    have hsub : {u : Fin N → ℝ | ¬ Function.Injective (shiftedVec g σ u)} ⊆
        ⋃ p : {p : Fin N × Fin N // p.1 ≠ p.2},
          {u : Fin N → ℝ | shiftedVec g σ u p.val.1 = shiftedVec g σ u p.val.2} := by
      intro u hu
      simp only [Function.Injective, not_forall] at hu
      obtain ⟨i, j, hij, hne⟩ := hu
      exact Set.mem_iUnion.mpr ⟨⟨(i, j), hne⟩, hij⟩
    refine measure_mono_null hsub (measure_iUnion_null fun ⟨⟨i, j⟩, hne⟩ => ?_)
    -- Split off coordinate `i` via `measurePreserving_piFinSuccAbove`.
    have hN_ne : N ≠ 0 := by intro h0; subst h0; exact Fin.elim0 i
    let N' := N - 1
    have hN_eq : N = N' + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hN_ne)).symm
    let eCast : Fin N ≃ Fin (N' + 1) := finCongr hN_eq
    have hmp_cast : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (N' + 1) => ℝ) eCast)
        (piUnifShift N W) (piUnifShift (N' + 1) W) :=
      measurePreserving_piCongrLeft (fun _ : Fin (N' + 1) => unifShiftMeasure W) eCast
    let i' : Fin (N' + 1) := eCast i
    let j' : Fin (N' + 1) := eCast j
    have hij' : i' ≠ j' := fun h => hne (eCast.injective h)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (N' + 1) => unifShiftMeasure W) i'
    let r : Fin N' := Classical.choose (Fin.exists_succAbove_eq hij'.symm)
    have hr : i'.succAbove r = j' := Classical.choose_spec (Fin.exists_succAbove_eq hij'.symm)
    let S : Set (ℝ × (Fin N' → ℝ)) := {p | g (σ i) + p.1 = g (σ j) + p.2 r}
    have hmp_tot : MeasurePreserving
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin (N' + 1) => ℝ) eCast).trans
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N' + 1) => ℝ) i'))
        (piUnifShift N W) ((unifShiftMeasure W).prod (piUnifShift N' W)) :=
      hmp.comp hmp_cast
    have hpre_eq : {u : Fin N → ℝ | shiftedVec g σ u i = shiftedVec g σ u j} =
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin (N' + 1) => ℝ) eCast).trans
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N' + 1) => ℝ) i')) ⁻¹' S := by
      ext u
      simp only [Set.mem_preimage, MeasurableEquiv.trans_apply, S, shiftedVec, Set.mem_setOf_eq,
        MeasurableEquiv.piFinSuccAbove_apply]
      have h1 : ((Fin.insertNthEquiv (fun _ : Fin (N' + 1) => ℝ) i').symm
          ((MeasurableEquiv.piCongrLeft (fun _ : Fin (N' + 1) => ℝ) eCast) u)).1 = u i := by
        simp [Fin.insertNthEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft', i']
      have h2 : ((Fin.insertNthEquiv (fun _ : Fin (N' + 1) => ℝ) i').symm
          ((MeasurableEquiv.piCongrLeft (fun _ : Fin (N' + 1) => ℝ) eCast) u)).2 r = u j := by
        change (Fin.removeNth i' (fun k => u (eCast.symm k))) r = u j
        rw [Fin.removeNth_apply, hr]
        simp [j']
      rw [h1, h2]
    have hSm : MeasurableSet S := by
      refine measurableSet_eq_fun ?_ ?_
      · exact measurable_const.add measurable_fst
      · exact measurable_const.add ((measurable_pi_apply _).comp measurable_snd)
    rw [hpre_eq, hmp_tot.measure_preimage hSm.nullMeasurableSet]
    have hprod : ((unifShiftMeasure W).prod (piUnifShift N' W)) S = 0 := by
      rw [Measure.prod_apply_symm hSm]
      refine le_antisymm ?_ bot_le
      refine (lintegral_mono fun y => ?_).trans_eq lintegral_zero
      have hslice : (fun a => (a, y)) ⁻¹' S = {g (σ j) + y r - g (σ i)} := by
        ext a; simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor <;> intro h <;> linarith
      dsimp only
      rw [hslice]
      simp only [unifShiftMeasure, smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurableSet_singleton _)]
      have hvol : volume ({g (σ j) + y r - g (σ i)} ∩ Set.Icc (-W) W) ≤
          volume ({g (σ j) + y r - g (σ i)} : Set ℝ) := measure_mono Set.inter_subset_left
      rw [le_antisymm (hvol.trans_eq Real.volume_singleton) bot_le, mul_zero]
    exact hprod
  simp [probPair, hzero_σ]

/-- Isolation failure probability bound via Fubini on `kthLo` and `kthHi`:
`probPair m (2k+1) W (∃ i, isMedianIdx k (shiftedVec g σ u) i ∧ ∃ j ≠ i, |H_j - H_i| ≤ Δ)
 ≤ (2k+1) * Δ / W`. -/
lemma probPair_isolation_fail_le (m k : ℕ) (hk : 1 ≤ k) (W Δ : ℝ) (hW : 0 < W) (hΔ : 0 ≤ Δ)
    (g : Equiv.Perm (Fin m) → ℝ) :
    letI : Fact (0 < W) := ⟨hW⟩
    probPair m (2 * k + 1) W (fun σ u =>
      Function.Injective (shiftedVec g σ u) ∧
      ∃ i : Fin (2 * k + 1), isMedianIdx k (shiftedVec g σ u) i ∧
        (Finset.univ.filter (fun j => shiftedVec g σ u j < shiftedVec g σ u i)).card = k ∧
        (Finset.univ.filter (fun j => shiftedVec g σ u i < shiftedVec g σ u j)).card = k ∧
        ∃ j : Fin (2 * k + 1), j ≠ i ∧ |shiftedVec g σ u j - shiftedVec g σ u i| ≤ Δ)
    ≤ ((2 * k + 1 : ℕ) : ℝ) * Δ / W := by
  letI : Fact (0 < W) := ⟨hW⟩
  -- Union bound over the median index `i : Fin (2*k+1)`.
  have hsingle : ∀ i : Fin (2 * k + 1),
      probPair m (2 * k + 1) W (fun σ u =>
        let y : Fin (2 * k) → ℝ := (shiftedVec g σ u) ∘ i.succAbove
        shiftedVec g σ u i ∈ Set.Icc (kthLo hk y) (kthLo hk y + Δ) ∪
                             Set.Icc (kthHi hk y - Δ) (kthHi hk y))
      ≤ Δ / W := by
    intro i
    have hσ_le : ∀ σ : Fin (2 * k + 1) → Equiv.Perm (Fin m),
        ((piUnifShift (2 * k + 1) W) {u |
          let y : Fin (2 * k) → ℝ := (shiftedVec g σ u) ∘ i.succAbove
          shiftedVec g σ u i ∈ Set.Icc (kthLo hk y) (kthLo hk y + Δ) ∪
                               Set.Icc (kthHi hk y - Δ) (kthHi hk y)}).toReal
        ≤ Δ / W := by
      intro σ
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (2 * k + 1) => unifShiftMeasure W) i
      let yOf (v : Fin (2 * k) → ℝ) : Fin (2 * k) → ℝ := fun r => g (σ (i.succAbove r)) + v r
      let S : Set (ℝ × (Fin (2 * k) → ℝ)) :=
        {p | g (σ i) + p.1 ∈ Set.Icc (kthLo hk (yOf p.2)) (kthLo hk (yOf p.2) + Δ) ∪
                            Set.Icc (kthHi hk (yOf p.2) - Δ) (kthHi hk (yOf p.2))}
      have hpre : {u : Fin (2 * k + 1) → ℝ |
          let y : Fin (2 * k) → ℝ := (shiftedVec g σ u) ∘ i.succAbove
          shiftedVec g σ u i ∈ Set.Icc (kthLo hk y) (kthLo hk y + Δ) ∪
                               Set.Icc (kthHi hk y - Δ) (kthHi hk y)} =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2 * k + 1) => ℝ) i) ⁻¹' S := rfl
      have hSm : MeasurableSet S := by
        have hc1 : Continuous (fun p : ℝ × (Fin (2 * k) → ℝ) => g (σ i) + p.1) :=
          continuous_const.add continuous_fst
        have hcy : Continuous (fun p : ℝ × (Fin (2 * k) → ℝ) => yOf p.2) :=
          continuous_pi (fun r => continuous_const.add ((continuous_apply r).comp continuous_snd))
        have hlo : Continuous (fun p : ℝ × (Fin (2 * k) → ℝ) => kthLo hk (yOf p.2)) :=
          (continuous_kthLo hk).comp hcy
        have hhi : Continuous (fun p : ℝ × (Fin (2 * k) → ℝ) => kthHi hk (yOf p.2)) :=
          (continuous_kthHi hk).comp hcy
        refine (isClosed_le hlo hc1 |>.inter (isClosed_le hc1 (hlo.add continuous_const))).union
               (isClosed_le (hhi.sub continuous_const) hc1 |>.inter (isClosed_le hc1 hhi))
               |>.measurableSet
      rw [hpre]
      have hmeas_eq : (piUnifShift (2 * k + 1) W)
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2 * k + 1) => ℝ) i) ⁻¹' S) =
          ((unifShiftMeasure W).prod (piUnifShift (2 * k) W)) S := by
        simpa [piUnifShift] using hmp.measure_preimage hSm.nullMeasurableSet
      rw [hmeas_eq, Measure.prod_apply_symm hSm]
      have hslice_le : ∀ v : Fin (2 * k) → ℝ,
          (unifShiftMeasure W) ((fun a => (a, v)) ⁻¹' S) ≤ ENNReal.ofReal (Δ / W) := by
        intro v
        let lo := kthLo hk (yOf v) - g (σ i)
        let hi := kthHi hk (yOf v) - g (σ i)
        have hsub : (fun a => (a, v)) ⁻¹' S = Set.Icc lo (lo + Δ) ∪ Set.Icc (hi - Δ) hi := by
          ext a
          simp only [Set.mem_preimage, S, Set.mem_setOf_eq, Set.mem_union, Set.mem_Icc, lo, hi]
          constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; exact ⟨by linarith, by linarith⟩
          · right; exact ⟨by linarith, by linarith⟩
          · left; exact ⟨by linarith, by linarith⟩
          · right; exact ⟨by linarith, by linarith⟩
        rw [hsub]
        have h1 : (unifShiftMeasure W) (Set.Icc lo (lo + Δ)) ≤ ENNReal.ofReal (Δ / (2 * W)) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (by
            have := unifShiftMeasure_Icc_le hW lo (lo + Δ) (by linarith)
            simpa using this)
        have h2 : (unifShiftMeasure W) (Set.Icc (hi - Δ) hi) ≤ ENNReal.ofReal (Δ / (2 * W)) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (by
            have := unifShiftMeasure_Icc_le hW (hi - Δ) hi (by linarith)
            simpa using this)
        calc (unifShiftMeasure W) (Set.Icc lo (lo + Δ) ∪ Set.Icc (hi - Δ) hi)
            ≤ (unifShiftMeasure W) (Set.Icc lo (lo + Δ)) + (unifShiftMeasure W) (Set.Icc (hi - Δ) hi) :=
              measure_union_le _ _
          _ ≤ ENNReal.ofReal (Δ / (2 * W)) + ENNReal.ofReal (Δ / (2 * W)) := add_le_add h1 h2
          _ = ENNReal.ofReal (Δ / W) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      have hint_le : ∫⁻ v, (unifShiftMeasure W) ((fun a => (a, v)) ⁻¹' S) ∂(piUnifShift (2 * k) W) ≤
          ENNReal.ofReal (Δ / W) := by
        calc ∫⁻ v, (unifShiftMeasure W) ((fun a => (a, v)) ⁻¹' S) ∂(piUnifShift (2 * k) W)
            ≤ ∫⁻ _v, ENNReal.ofReal (Δ / W) ∂(piUnifShift (2 * k) W) :=
              lintegral_mono hslice_le
          _ = ENNReal.ofReal (Δ / W) := by simp
      calc (∫⁻ v, (unifShiftMeasure W) ((fun a => (a, v)) ⁻¹' S) ∂(piUnifShift (2 * k) W)).toReal
          ≤ (ENNReal.ofReal (Δ / W)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hint_le
        _ = Δ / W := ENNReal.toReal_ofReal (by positivity)
    calc probPair m (2 * k + 1) W _
        ≤ (∑ _σ : Fin (2 * k + 1) → Equiv.Perm (Fin m), (Δ / W)) / ((m.factorial : ℝ) ^ (2 * k + 1)) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum (fun σ _ => hσ_le σ)) (by positivity)
      _ = Δ / W := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_perm,
            Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
          have hpos : ((m.factorial : ℝ) ^ (2 * k + 1)) ≠ 0 := by positivity
          exact mul_div_cancel_left₀ _ hpos
  have hstep : probPair m (2 * k + 1) W (fun σ u =>
      Function.Injective (shiftedVec g σ u) ∧
      ∃ i : Fin (2 * k + 1), isMedianIdx k (shiftedVec g σ u) i ∧
        (Finset.univ.filter (fun j => shiftedVec g σ u j < shiftedVec g σ u i)).card = k ∧
        (Finset.univ.filter (fun j => shiftedVec g σ u i < shiftedVec g σ u j)).card = k ∧
        ∃ j : Fin (2 * k + 1), j ≠ i ∧ |shiftedVec g σ u j - shiftedVec g σ u i| ≤ Δ) ≤
      ∑ i : Fin (2 * k + 1), probPair m (2 * k + 1) W (fun σ u =>
        let y : Fin (2 * k) → ℝ := (shiftedVec g σ u) ∘ i.succAbove
        shiftedVec g σ u i ∈ Set.Icc (kthLo hk y) (kthLo hk y + Δ) ∪
                             Set.Icc (kthHi hk y - Δ) (kthHi hk y)) := by
    have hunion : ∀ s : Finset (Fin (2 * k + 1)),
        probPair m (2 * k + 1) W (fun σ u => ∃ i ∈ s,
          let y : Fin (2 * k) → ℝ := (shiftedVec g σ u) ∘ i.succAbove
          shiftedVec g σ u i ∈ Set.Icc (kthLo hk y) (kthLo hk y + Δ) ∪
                               Set.Icc (kthHi hk y - Δ) (kthHi hk y)) ≤
        ∑ i ∈ s, probPair m (2 * k + 1) W (fun σ u =>
          let y : Fin (2 * k) → ℝ := (shiftedVec g σ u) ∘ i.succAbove
          shiftedVec g σ u i ∈ Set.Icc (kthLo hk y) (kthLo hk y + Δ) ∪
                               Set.Icc (kthHi hk y - Δ) (kthHi hk y)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [probPair]
      | @insert i s hnot ih =>
        rw [Finset.sum_insert hnot]
        calc probPair m (2 * k + 1) W (fun σ u => ∃ j ∈ insert i s, _)
            = probPair m (2 * k + 1) W (fun σ u => _ ∨ ∃ j ∈ s, _) := by
              congr 1; funext σ; congr 1; funext u
              simp [Finset.mem_insert]
          _ ≤ _ + probPair m (2 * k + 1) W (fun σ u => ∃ j ∈ s, _) := probPair_union_le _ _ _ _ _
          _ ≤ _ + ∑ j ∈ s, _ := add_le_add le_rfl ih
    refine le_trans (probPair_mono m (2 * k + 1) W ?_) (hunion Finset.univ)
    intro σ u ⟨hinj, i, hm, hb, ha, hfail⟩
    exact ⟨i, Finset.mem_univ i, median_isolation_fail_implies_mem_kth hk _ hinj i hm hb ha Δ hfail⟩
  calc _ ≤ ∑ i : Fin (2 * k + 1), (Δ / W) := hstep.trans (Finset.sum_le_sum (fun i _ => hsingle i))
    _ = ((2 * k + 1 : ℕ) : ℝ) * Δ / W := by simp [mul_div_assoc]

/-- Chebyshev bound for i.i.d. Bernoulli sum under `probPair`:
`P(∑ 1_{H_i < α} ≥ k + 1) ≤ 1 / (4 * N * (1/2 - mixCDF W g α)²)` when `mixCDF W g α < 1/2`. -/
lemma probPair_binomial_upper_chebyshev (m k : ℕ) (W α : ℝ) (hW : 0 < W)
    (g : Equiv.Perm (Fin m) → ℝ)
    (hgap : mixCDF W g α < 1 / 2) :
    letI : Fact (0 < W) := ⟨hW⟩
    let p := mixCDF W g α
    let N := 2 * k + 1
    probPair m N W (fun σ u =>
      k + 1 ≤ (Finset.univ.filter (fun i : Fin N => shiftedVec g σ u i < α)).card)
    ≤ 1 / (4 * (N : ℝ) * (1 / 2 - p) ^ 2) := by
  letI : Fact (0 < W) := ⟨hW⟩
  intro p N
  let Δ := 1 / 2 - p
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by dsimp [N]; omega)
  -- Define centered indicator Z_i(σ, u) = 1_{H_i < α} - p.
  -- Show E[Z_i] = 0, E[Z_i^2] = p(1-p) ≤ 1/4, E[Z_i Z_j] = 0 for i ≠ j.
  let ind (σ_i : Equiv.Perm (Fin m)) (u_i : ℝ) : ℝ :=
    if g σ_i + u_i < α then 1 - p else -p
  have hind_bdd : ∀ σ_i u_i, |ind σ_i u_i| ≤ 1 := by
    intro σ_i u_i
    have hp0 : 0 ≤ p := mixCDF_nonneg W g α
    have hp1 : p ≤ 1 := mixCDF_le_one W g α
    dsimp [ind]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hp_eq : (∑ σ_i : Equiv.Perm (Fin m),
      ((unifShiftMeasure W) {u | g σ_i + u < α}).toReal) / (m.factorial : ℝ) = p := by
    have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hIio : ∀ σ_i, ((unifShiftMeasure W) {u | g σ_i + u < α}).toReal = unifCDF W (α - g σ_i) := by
      intro σ_i
      have hset : {u : ℝ | g σ_i + u < α} = Set.Iio (α - g σ_i) := by
        ext u; simp only [Set.mem_setOf_eq, Set.mem_Iio]; constructor <;> intro h <;> linarith
      rw [hset]
      have hnull : (unifShiftMeasure W) {α - g σ_i} = 0 := by
        simp only [unifShiftMeasure, Measure.smul_apply, smul_eq_mul,
          Measure.restrict_apply (measurableSet_singleton _)]
        have hvol : volume ({α - g σ_i} ∩ Set.Icc (-W) W) ≤ volume ({α - g σ_i} : Set ℝ) :=
          measure_mono Set.inter_subset_left
        rw [le_antisymm (hvol.trans_eq Real.volume_singleton) bot_le, mul_zero]
      have heq : (unifShiftMeasure W) (Set.Iio (α - g σ_i)) =
          (unifShiftMeasure W) (Set.Iic (α - g σ_i)) := by
        apply le_antisymm (measure_mono Set.Iio_subset_Iic_self)
        calc (unifShiftMeasure W) (Set.Iic (α - g σ_i))
            = (unifShiftMeasure W) (Set.Iio (α - g σ_i) ∪ {α - g σ_i}) := by
              rw [Set.Iio_union_right]
          _ ≤ (unifShiftMeasure W) (Set.Iio (α - g σ_i)) + (unifShiftMeasure W) {α - g σ_i} :=
              measure_union_le _ _
          _ = (unifShiftMeasure W) (Set.Iio (α - g σ_i)) := by rw [hnull, add_zero]
      rw [heq, unifShiftMeasure_Iic hW]
    simp_rw [hIio]; rfl
  have hmean0 : (∑ σ_i : Equiv.Perm (Fin m), ∫ u, ind σ_i u ∂(unifShiftMeasure W)) / (m.factorial : ℝ) = 0 := by
    have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hI : ∀ σ_i, ∫ u, ind σ_i u ∂(unifShiftMeasure W) =
        ((unifShiftMeasure W) {u | g σ_i + u < α}).toReal - p := by
      intro σ_i
      have hm : MeasurableSet {u : ℝ | g σ_i + u < α} :=
        measurableSet_lt (measurable_const.add measurable_id) measurable_const
      have heq : (fun u => ind σ_i u) = fun u =>
          ({u | g σ_i + u < α}.indicator (fun _ => (1 : ℝ)) u) - p := by
        funext u; dsimp [ind, Set.indicator]; split_ifs <;> ring
      rw [show (fun u => ind σ_i u) = fun u =>
          ({u | g σ_i + u < α}.indicator (fun _ => (1 : ℝ)) u) - p from heq,
        integral_sub (integrable_const (1 : ℝ) |>.indicator hm) (integrable_const p),
        integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one,
        integral_const, probReal_univ, one_smul, Measure.real_def]
    simp_rw [hI, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hfac_pos.ne', hp_eq, sub_self]
  have hvar_le : (∑ σ_i : Equiv.Perm (Fin m), ∫ u, (ind σ_i u) ^ 2 ∂(unifShiftMeasure W)) / (m.factorial : ℝ) ≤ 1 / 4 := by
    have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hI : ∀ σ_i, ∫ u, (ind σ_i u) ^ 2 ∂(unifShiftMeasure W) =
        (1 - 2 * p) * ((unifShiftMeasure W) {u | g σ_i + u < α}).toReal + p ^ 2 := by
      intro σ_i
      have hm : MeasurableSet {u : ℝ | g σ_i + u < α} :=
        measurableSet_lt (measurable_const.add measurable_id) measurable_const
      have heq : (fun u => (ind σ_i u) ^ 2) = fun u =>
          (1 - 2 * p) * ({u | g σ_i + u < α}.indicator (fun _ => (1 : ℝ)) u) + p ^ 2 := by
        funext u; dsimp [ind, Set.indicator]; split_ifs <;> ring
      rw [show (fun u => (ind σ_i u) ^ 2) = fun u =>
          (1 - 2 * p) * ({u | g σ_i + u < α}.indicator (fun _ => (1 : ℝ)) u) + p ^ 2 from heq,
        integral_add ((integrable_const (1 : ℝ) |>.indicator hm).const_mul _) (integrable_const _),
        integral_const_mul, integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one,
        integral_const, probReal_univ, one_smul, Measure.real_def]
    have hI_sum : ∑ σ_i : Equiv.Perm (Fin m), ∫ u, (ind σ_i u) ^ 2 ∂(unifShiftMeasure W) =
        (1 - 2 * p) * (∑ σ_i : Equiv.Perm (Fin m), ((unifShiftMeasure W) {u | g σ_i + u < α}).toReal) +
        (m.factorial : ℝ) * p ^ 2 := by
      simp_rw [hI]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [hI_sum, add_div, mul_div_assoc, mul_div_cancel_left₀ _ hfac_pos.ne', hp_eq]
    nlinarith
  -- Now apply Markov to `(∑_i ind (σ i) (u i))^2 ≥ (N * Δ)^2`.
  have hmarkov_ev : ∀ σ u,
      k + 1 ≤ (Finset.univ.filter (fun i : Fin N => shiftedVec g σ u i < α)).card →
      ((N : ℝ) * Δ) ^ 2 ≤ (∑ i : Fin N, ind (σ i) (u i)) ^ 2 := by
    intro σ u hc
    have hsum_eq : ∑ i : Fin N, ind (σ i) (u i) =
        ((Finset.univ.filter (fun i : Fin N => shiftedVec g σ u i < α)).card : ℝ) - (N : ℝ) * p := by
      have : (fun i : Fin N => ind (σ i) (u i)) =
          fun i => (if shiftedVec g σ u i < α then (1 : ℝ) else 0) - p := by
        funext i; unfold ind shiftedVec; split_ifs <;> ring
      rw [this, Finset.sum_sub_distrib, ← Finset.sum_filter,
        Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hge : (N : ℝ) * Δ ≤ ∑ i : Fin N, ind (σ i) (u i) := by
      rw [hsum_eq]
      have hc' : (k : ℝ) + 1 ≤ ((Finset.univ.filter (fun i : Fin N => shiftedVec g σ u i < α)).card : ℝ) := by
        exact_mod_cast hc
      have hNr : (N : ℝ) = 2 * (k : ℝ) + 1 := by dsimp [N]; push_cast; ring
      dsimp [Δ]; linarith
    exact pow_le_pow_left₀ (by positivity) hge 2
  have hE_sq : (∑ σ : Fin N → Equiv.Perm (Fin m),
      ∫ u, (∑ i : Fin N, ind (σ i) (u i)) ^ 2 ∂(piUnifShift N W)) / ((m.factorial : ℝ) ^ N)
      ≤ (N : ℝ) / 4 := by
    have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hind_int1 : ∀ (σ_i : Equiv.Perm (Fin m)),
        Integrable (fun u_i : ℝ => ind σ_i u_i) (unifShiftMeasure W) := fun σ_i =>
      Integrable.of_bound
        ((Measurable.ite (measurableSet_lt (measurable_const.add measurable_id) measurable_const)
          measurable_const measurable_const).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun u_i => by rw [Real.norm_eq_abs]; exact hind_bdd σ_i u_i)
    have hind_int2 : ∀ (σ_i : Equiv.Perm (Fin m)),
        Integrable (fun u_i : ℝ => (ind σ_i u_i) ^ 2) (unifShiftMeasure W) := fun σ_i =>
      Integrable.of_bound
        (((Measurable.ite (measurableSet_lt (measurable_const.add measurable_id) measurable_const)
          measurable_const measurable_const).pow_const 2).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun u_i => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h := pow_le_pow_left₀ (abs_nonneg _) (hind_bdd σ_i u_i) 2
          simpa using h)
    -- Helper: expectation of a single coordinate function `f (σ i) (u i)`.
    have hsingle_exp : ∀ (i : Fin N) (f : Equiv.Perm (Fin m) → ℝ → ℝ),
        (∀ σ_i, Integrable (f σ_i) (unifShiftMeasure W)) →
        (∑ σ : Fin N → Equiv.Perm (Fin m), ∫ u, f (σ i) (u i) ∂(piUnifShift N W)) /
          ((m.factorial : ℝ) ^ N) =
        (∑ σ_i : Equiv.Perm (Fin m), ∫ a, f σ_i a ∂(unifShiftMeasure W)) / (m.factorial : ℝ) := by
      intro i f hf
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (2 * k + 1) => unifShiftMeasure W) i
      have hint_u : ∀ σ : Fin (2 * k + 1) → Equiv.Perm (Fin m),
          ∫ u, f (σ i) (u i) ∂(piUnifShift (2 * k + 1) W) = ∫ a, f (σ i) a ∂(unifShiftMeasure W) := by
        intro σ
        have heq := hmp.integral_comp' (g := fun p : ℝ × (Fin (2 * k) → ℝ) => f (σ i) p.1)
        have hcomp : ∫ u, f (σ i) (u i) ∂(piUnifShift (2 * k + 1) W) =
            ∫ p : ℝ × (Fin (2 * k) → ℝ), f (σ i) p.1 ∂((unifShiftMeasure W).prod (piUnifShift (2 * k) W)) := by
          have heq := hmp.integral_comp' (g := fun p : ℝ × (Fin (2 * k) → ℝ) => f (σ i) p.1)
          exact heq
        rw [hcomp, integral_prod (fun p : ℝ × (Fin (2 * k) → ℝ) => f (σ i) p.1)
          ((hf (σ i)).comp_fst (piUnifShift (2 * k) W))]
        simp_rw [integral_const, probReal_univ, one_smul]
      change (∑ σ : Fin (2 * k + 1) → Equiv.Perm (Fin m), ∫ u, f (σ i) (u i) ∂(piUnifShift (2 * k + 1) W)) /
        ((m.factorial : ℝ) ^ (2 * k + 1)) = _
      simp_rw [hint_u]
      let eσ' : Equiv.Perm (Fin m) × ((j : Fin (2 * k)) → (fun _ : Fin (2 * k + 1) => Equiv.Perm (Fin m)) (i.succAbove j)) ≃
          (Fin (2 * k + 1) → Equiv.Perm (Fin m)) :=
        (Fin.insertNthEquiv (fun _ : Fin (2 * k + 1) => Equiv.Perm (Fin m)) i)
      have hsum_eq : ∑ σ : Fin (2 * k + 1) → Equiv.Perm (Fin m), ∫ a, f (σ i) a ∂(unifShiftMeasure W) =
          (∑ σ_i : Equiv.Perm (Fin m), ∫ a, f σ_i a ∂(unifShiftMeasure W)) * (m.factorial : ℝ) ^ (2 * k) := by
        rw [← Equiv.sum_comp eσ', Fintype.sum_prod_type]
        have he1 : ∀ p, eσ' p i = p.1 := fun p => by
          dsimp [eσ', Fin.insertNthEquiv]
          exact Fin.insertNth_apply_same (α := fun _ => Equiv.Perm (Fin m)) i p.1 p.2
        simp_rw [he1]
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_perm,
          Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
        rw [← Finset.mul_sum, mul_comm]
      rw [hsum_eq, show (m.factorial : ℝ) ^ (2 * k + 1) = (m.factorial : ℝ) * (m.factorial : ℝ) ^ (2 * k) by
        rw [pow_succ']]
      field_simp [hfac_pos.ne']
    -- Helper: cross term vanishes for i ≠ j by independence and hmean0.
    have hcross_zero : ∀ (i j : Fin N), i ≠ j →
        (∑ σ : Fin N → Equiv.Perm (Fin m), ∫ u, ind (σ i) (u i) * ind (σ j) (u j) ∂(piUnifShift N W)) /
          ((m.factorial : ℝ) ^ N) = 0 := by
      intro i j hij
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (2 * k + 1) => unifShiftMeasure W) i
      let j' : Fin (2 * k) := Classical.choose (Fin.exists_succAbove_eq hij.symm)
      have hj' : i.succAbove j' = j := Classical.choose_spec (Fin.exists_succAbove_eq hij.symm)
      have hint_u : ∀ σ : Fin (2 * k + 1) → Equiv.Perm (Fin m),
          ∫ u, ind (σ i) (u i) * ind (σ j) (u j) ∂(piUnifShift (2 * k + 1) W) =
          (∫ a, ind (σ i) a ∂(unifShiftMeasure W)) *
          (∫ v, ind (σ j) (v j') ∂(piUnifShift (2 * k) W)) := by
        intro σ
        have hcomp : ∫ u, ind (σ i) (u i) * ind (σ j) (u j) ∂(piUnifShift (2 * k + 1) W) =
            ∫ p : ℝ × (Fin (2 * k) → ℝ), ind (σ i) p.1 * ind (σ j) (p.2 j')
              ∂((unifShiftMeasure W).prod (piUnifShift (2 * k) W)) := by
          have heq := hmp.integral_comp'
            (g := fun p : ℝ × (Fin (2 * k) → ℝ) => ind (σ i) p.1 * ind (σ j) (p.2 j'))
          refine (Eq.trans ?_ heq)
          congr 1; funext u
          change ind (σ i) (u i) * ind (σ j) (u j) = ind (σ i) (u i) * ind (σ j) (u (i.succAbove j'))
          rw [hj']
        rw [hcomp]
        exact integral_prod_mul (μ := unifShiftMeasure W) (ν := piUnifShift (2 * k) W)
          (fun a => ind (σ i) a) (fun v => ind (σ j) (v j'))
      change (∑ σ : Fin (2 * k + 1) → Equiv.Perm (Fin m),
        ∫ u, ind (σ i) (u i) * ind (σ j) (u j) ∂(piUnifShift (2 * k + 1) W)) /
        ((m.factorial : ℝ) ^ (2 * k + 1)) = 0
      simp_rw [hint_u]
      let eσ' : Equiv.Perm (Fin m) × ((r : Fin (2 * k)) → (fun _ : Fin (2 * k + 1) => Equiv.Perm (Fin m)) (i.succAbove r)) ≃
          (Fin (2 * k + 1) → Equiv.Perm (Fin m)) :=
        (Fin.insertNthEquiv (fun _ : Fin (2 * k + 1) => Equiv.Perm (Fin m)) i)
      have hsum_eq : ∑ σ : Fin (2 * k + 1) → Equiv.Perm (Fin m),
          (∫ a, ind (σ i) a ∂(unifShiftMeasure W)) *
          (∫ v, ind (σ j) (v j') ∂(piUnifShift (2 * k) W)) = 0 := by
        rw [← Equiv.sum_comp eσ', Fintype.sum_prod_type]
        have he1 : ∀ p, eσ' p i = p.1 := fun p => by
          dsimp [eσ', Fin.insertNthEquiv]
          exact Fin.insertNth_apply_same (α := fun _ => Equiv.Perm (Fin m)) i p.1 p.2
        have he2 : ∀ p, eσ' p j = p.2 j' := fun p => by
          rw [← hj']; dsimp [eσ', Fin.insertNthEquiv]
          exact Fin.insertNth_apply_succAbove (α := fun _ => Equiv.Perm (Fin m)) i p.1 p.2 j'
        simp_rw [he1, he2]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
        have h0 : ∑ σ_i : Equiv.Perm (Fin m), ∫ a, ind σ_i a ∂(unifShiftMeasure W) = 0 :=
          (div_eq_zero_iff.mp hmean0).resolve_right hfac_pos.ne'
        rw [h0, zero_mul]
      rw [hsum_eq, zero_div]
    -- Expand the square!
    have hint_prod : ∀ (σ : Fin N → Equiv.Perm (Fin m)) (i j : Fin N),
        Integrable (fun u : Fin N → ℝ => ind (σ i) (u i) * ind (σ j) (u j)) (piUnifShift N W) := by
      intro σ i j
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun u => ?_)
      · exact ((Measurable.ite (measurableSet_lt (measurable_const.add (measurable_pi_apply i)) measurable_const)
          measurable_const measurable_const).mul
          (Measurable.ite (measurableSet_lt (measurable_const.add (measurable_pi_apply j)) measurable_const)
          measurable_const measurable_const)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        have h1 := hind_bdd (σ i) (u i)
        have h2 := hind_bdd (σ j) (u j)
        nlinarith [abs_nonneg (ind (σ i) (u i)), abs_nonneg (ind (σ j) (u j))]
    calc (∑ σ : Fin N → Equiv.Perm (Fin m),
            ∫ u, (∑ i : Fin N, ind (σ i) (u i)) ^ 2 ∂(piUnifShift N W)) / ((m.factorial : ℝ) ^ N)
        = (∑ σ : Fin N → Equiv.Perm (Fin m), ∑ i : Fin N, ∑ j : Fin N,
            ∫ u, ind (σ i) (u i) * ind (σ j) (u j) ∂(piUnifShift N W)) / ((m.factorial : ℝ) ^ N) := by
          congr 1; refine Finset.sum_congr rfl (fun σ _ => ?_)
          simp_rw [sq, Finset.sum_mul_sum]
          rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint_prod σ i j))]
          congr 1; funext i
          exact integral_finsetSum _ (fun j _ => hint_prod σ i j)
      _ = ∑ i : Fin N, ∑ j : Fin N,
            (∑ σ : Fin N → Equiv.Perm (Fin m), ∫ u, ind (σ i) (u i) * ind (σ j) (u j) ∂(piUnifShift N W)) / ((m.factorial : ℝ) ^ N) := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm, Finset.sum_div]
      _ = ∑ i : Fin N,
            (∑ σ : Fin N → Equiv.Perm (Fin m), ∫ u, (ind (σ i) (u i)) ^ 2 ∂(piUnifShift N W)) / ((m.factorial : ℝ) ^ N) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_eq_single i]
          · simp_rw [← sq]
          · intro j _ hne; exact hcross_zero i j (Ne.symm hne)
          · intro h; exact (h (Finset.mem_univ i)).elim
      _ = ∑ _i : Fin N,
            (∑ σ_i : Equiv.Perm (Fin m), ∫ a, (ind σ_i a) ^ 2 ∂(unifShiftMeasure W)) / (m.factorial : ℝ) := by
          refine Finset.sum_congr rfl (fun i _ => hsingle_exp i (fun σ_i a => (ind σ_i a) ^ 2) hind_int2)
      _ ≤ ∑ _i : Fin N, (1 / 4 : ℝ) := Finset.sum_le_sum (fun _ _ => hvar_le)
      _ = (N : ℝ) / 4 := by simp [div_eq_mul_inv]
  have hprob_le : probPair m N W (fun σ u =>
      k + 1 ≤ (Finset.univ.filter (fun i : Fin N => shiftedVec g σ u i < α)).card) *
      ((N : ℝ) * Δ) ^ 2 ≤
      (∑ σ : Fin N → Equiv.Perm (Fin m),
        ∫ u, (∑ i : Fin N, ind (σ i) (u i)) ^ 2 ∂(piUnifShift N W)) / ((m.factorial : ℝ) ^ N) := by
    rw [probPair, div_mul_eq_mul_div, Finset.sum_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine Finset.sum_le_sum (fun σ _ => ?_)
    have hEm : MeasurableSet {u : Fin N → ℝ |
        k + 1 ≤ (Finset.univ.filter (fun i : Fin N => shiftedVec g σ u i < α)).card} := by
      have : Measurable (fun u : Fin N → ℝ =>
          (Finset.univ.filter (fun i : Fin N => shiftedVec g σ u i < α)).card) := by
        have hsum_eq : (fun u : Fin N → ℝ =>
            (Finset.univ.filter (fun i : Fin N => shiftedVec g σ u i < α)).card) =
            fun u => ∑ i : Fin N, if shiftedVec g σ u i < α then 1 else 0 := by
          funext u; rw [Finset.card_filter]
        rw [hsum_eq]
        refine Finset.measurable_sum _ (fun i _ => ?_)
        exact Measurable.ite
          (measurableSet_lt (measurable_const.add (measurable_pi_apply i)) measurable_const)
          measurable_const measurable_const
      exact this (measurableSet_Ici)
    have hInt : Integrable (fun u : Fin N → ℝ => (∑ i : Fin N, ind (σ i) (u i)) ^ 2)
        (piUnifShift N W) := by
      refine Integrable.of_bound ?_ ((N : ℝ) ^ 2) (Filter.Eventually.of_forall fun u => ?_)
      · refine (Finset.measurable_sum _ (fun i _ => ?_)).pow_const 2 |>.aestronglyMeasurable
        exact Measurable.ite
          (measurableSet_lt (measurable_const.add (measurable_pi_apply i)) measurable_const)
          measurable_const measurable_const
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        calc |∑ i : Fin N, ind (σ i) (u i)|
            ≤ ∑ i : Fin N, |ind (σ i) (u i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hind_bdd _ _)
          _ = (N : ℝ) := by simp
    have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _)) hInt.integrableOn hEm
      (fun u hu => hmarkov_ev σ u hu)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h1
    exact h1.trans (setIntegral_le_integral hInt (Filter.Eventually.of_forall fun _ => sq_nonneg _))
  have hden_pos : 0 < ((N : ℝ) * Δ) ^ 2 := by positivity
  calc probPair m N W _
      ≤ ((N : ℝ) / 4) / ((N : ℝ) * Δ) ^ 2 := (le_div_iff₀ hden_pos).mpr (hprob_le.trans hE_sq)
    _ = 1 / (4 * (N : ℝ) * Δ ^ 2) := by field_simp [hN_pos.ne', hΔ_pos.ne']

end PosetConvergence
