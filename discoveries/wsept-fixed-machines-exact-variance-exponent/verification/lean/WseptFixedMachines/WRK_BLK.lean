import WseptFixedMachines.HSB
import WseptFixedMachines.Reduction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Lemmas WRK and BLK

- **Lemma WRK** (`wrk_OPT_bound`, `wrk_for_exponent`):
  `cW m * (∫ u in (0:ℝ)..I.tstar, I.Q u) ^ 2 ≤ (OPT m n hm I.eqRatio).toReal`,
  where `cW m := min (1 / (8 * m)) (cH m / (4 * m ^ 2))`.
- **Lemma BLK** (`blk_start_bound`):
  For static list scheduling of `I.eqRatio` in any order `ord : Fin n ≃ Fin n` and any job `j`:
  `(∫⁻ x, (staticListPolicy hm ord).startTime hm x j ∂μ).toReal ≤ CB m * √OPT(I.eqRatio)`,
  where `CB m := (1 + 1 / m!) / √(cW m) + (4 * m / ((m - 1) * m!)) / √(cH m)` (independent of `Δ`!).
  (In fact we prove the sharper raw bound `∫_0^{t*} Q_S + (1/m!) ∫_{t*}^∞ Q_S^m`, which avoids
  dyadic shells and handles `t* = 0` and `|S| < m` uniformly, and then weaken to `CB m`.)
-/

namespace WseptFixedMachines

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The WRK constant `c_W(m) = min(1/(8m), c_H(m)/(4m^2))`. -/
noncomputable def cW (m : ℕ) : ℝ := min (1 / (8 * (m : ℝ))) (cH m / (4 * (m : ℝ) ^ 2))

/-- The Δ-free BLK constant `C_B(m) = (1 + 1/m!) c_W^{-1/2} + (4m / ((m-1) m!)) c_H^{-1/2}`. -/
noncomputable def CB (m : ℕ) : ℝ :=
  (1 + 1 / (m.factorial : ℝ)) / Real.sqrt (cW m) +
    (4 * (m : ℝ) / (((m : ℝ) - 1) * (m.factorial : ℝ))) / Real.sqrt (cH m)

lemma cW_pos {m : ℕ} (hm : 0 < m) : 0 < cW m := by
  unfold cW; refine lt_min (by positivity) ?_; have := cH_pos hm; positivity

lemma CB_nonneg {m : ℕ} (hm : 2 ≤ m) : 0 ≤ CB m := by
  unfold CB
  have hm0 : 0 < m := by omega
  have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have := cW_pos hm0; have := cH_pos hm0
  positivity

/-! ## Elementary helper: disjoint ordered intervals on a single machine -/

lemma sum_durations_le_of_ordered {n : ℕ} (start : Fin n → ℝ≥0∞) (p : Fin n → ℝ≥0)
    (rank : Fin n → Fin (n + 1)) :
    ∀ (K : Finset (Fin n)) (b : ℝ≥0∞),
      (∀ j ∈ K, start j + (p j : ℝ≥0∞) ≤ b) →
      (∀ j₁ ∈ K, ∀ j₂ ∈ K, rank j₁ < rank j₂ → start j₁ + (p j₁ : ℝ≥0∞) ≤ start j₂) →
      (∀ j₁ ∈ K, ∀ j₂ ∈ K, j₁ ≠ j₂ → rank j₁ ≠ rank j₂) →
      ∑ j ∈ K, (p j : ℝ≥0∞) ≤ b := by
  intro K
  induction hcard : K.card using Nat.strong_induction_on generalizing K with
  | ind c ih =>
    intro b hle hord hdisj
    by_cases hK : K = ∅
    · subst hK; simp
    · have hne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hK
      obtain ⟨jmax, hjmax, hmax⟩ := Finset.exists_max_image K rank hne
      let K' := K.erase jmax
      have hcard' : K'.card < c := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hjmax
      have hIH := ih K'.card hcard' K' rfl (start jmax)
        (fun j hj => by
          have hjK := (Finset.mem_erase.mp hj).2
          have hne_j := (Finset.mem_erase.mp hj).1
          exact hord j hjK jmax hjmax (lt_of_le_of_ne (hmax j hjK) (hdisj j hjK jmax hjmax hne_j)))
        (fun j₁ hj₁ j₂ hj₂ hlt => hord j₁ (Finset.mem_erase.mp hj₁).2 j₂ (Finset.mem_erase.mp hj₂).2 hlt)
        (fun j₁ hj₁ j₂ hj₂ hne => hdisj j₁ (Finset.mem_erase.mp hj₁).2 j₂ (Finset.mem_erase.mp hj₂).2 hne)
      calc ∑ j ∈ K, (p j : ℝ≥0∞)
          = (p jmax : ℝ≥0∞) + ∑ j ∈ K', (p j : ℝ≥0∞) := (Finset.add_sum_erase K _ hjmax).symm
        _ ≤ (p jmax : ℝ≥0∞) + start jmax := add_le_add le_rfl hIH
        _ = start jmax + (p jmax : ℝ≥0∞) := add_comm _ _
        _ ≤ b := hle jmax hjmax

/-! ## Elementary symmetric polynomial bound `e_m(q) ≤ (∑ q)^m / m!` -/

lemma elem_symm_le_pow_div_factorial {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (q : ι → ℝ) (hq : ∀ i ∈ S, 0 ≤ q i) (m : ℕ) :
    ∑ T ∈ S.powersetCard m, ∏ i ∈ T, q i ≤ (∑ i ∈ S, q i) ^ m / (m.factorial : ℝ) := by
  classical
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [le_div_iff₀ hfac_pos, mul_comm]
  -- Each m-subset T corresponds to m! injective functions Fin m → S with range T
  have hlhs : (m.factorial : ℝ) * ∑ T ∈ S.powersetCard m, ∏ i ∈ T, q i =
      ∑ f ∈ (Finset.univ : Finset (Fin m → ι)).filter (fun f => Function.Injective f ∧ ∀ a, f a ∈ S),
        ∏ a : Fin m, q (f a) := by
    rw [Finset.mul_sum]
    -- Partition injective maps f by their image Finset.image f Finset.univ ∈ S.powersetCard m
    let fiber (T : Finset ι) :=
      ((Finset.univ : Finset (Fin m → ι)).filter fun f =>
        Function.Injective f ∧ Finset.univ.image f = T)
    have hdisj : Set.PairwiseDisjoint (↑(S.powersetCard m) : Set (Finset ι)) fiber := by
      intro T₁ _ T₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro f hf1 hf2
      exact hne ((Finset.mem_filter.mp hf1).2.2.symm.trans (Finset.mem_filter.mp hf2).2.2)
    have hunion : (Finset.univ : Finset (Fin m → ι)).filter (fun f => Function.Injective f ∧ ∀ a, f a ∈ S) =
        (S.powersetCard m).biUnion fiber := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, fiber]
      constructor
      · rintro ⟨hinj, hmem⟩
        refine ⟨Finset.univ.image f, ⟨fun x hx => by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact hmem a,
          by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩,
          hinj, rfl⟩
      · rintro ⟨T, ⟨hTS, _⟩, hinj, himg⟩
        exact ⟨hinj, fun a => hTS (himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ a))⟩
    rw [hunion, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTcard : T.card = m := (Finset.mem_powersetCard.mp hT).2
    have hprod_eq : ∀ f ∈ fiber T, ∏ a : Fin m, q (f a) = ∏ i ∈ T, q i := by
      intro f hf
      obtain ⟨hinj, himg⟩ := (Finset.mem_filter.mp hf).2
      rw [← himg, Finset.prod_image (fun a _ b _ hab => hinj hab)]
    rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Count of bijections Fin m ≃ T is m!
    have hcard_fiber : (fiber T).card = m.factorial := by
      let e : {f : Fin m → ι // Function.Injective f ∧ Finset.univ.image f = T} ≃ (Fin m ≃ T) :=
        { toFun := fun ⟨f, hinj, himg⟩ =>
            Equiv.ofBijective (fun a => ⟨f a, himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
              ⟨fun a b hab => hinj (congrArg Subtype.val hab),
               fun ⟨x, hx⟩ => by
                 rw [← himg] at hx; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨a, rfl⟩⟩
          invFun := fun g =>
            ⟨fun a => (g a).1,
             fun a b hab => g.injective (Subtype.ext hab),
             by ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨fun ⟨a, ha⟩ => ha ▸ (g a).2, fun hx => ⟨g.symm ⟨x, hx⟩, by simp⟩⟩⟩
          left_inv := fun ⟨f, _, _⟩ => rfl
          right_inv := fun g => by ext a; rfl }
      have hfc : (fiber T).card = Fintype.card {f : Fin m → ι // Function.Injective f ∧ Finset.univ.image f = T} :=
        (Fintype.card_subtype _).symm
      rw [hfc, Fintype.card_congr e,
        Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m))
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard]))),
        Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hcard_fiber.symm
  rw [hlhs]
  calc ∑ f ∈ (Finset.univ : Finset (Fin m → ι)).filter (fun f => Function.Injective f ∧ ∀ a, f a ∈ S),
        ∏ a : Fin m, q (f a)
      ≤ ∑ f ∈ (Finset.univ : Finset (Fin m → ι)).filter (fun f => ∀ a, f a ∈ S),
        ∏ a : Fin m, q (f a) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.2⟩)
          (fun f hf _ => Finset.prod_nonneg fun a _ => hq (f a) ((Finset.mem_filter.mp hf).2 a))
    _ = ∑ f : Fin m → S, ∏ a : Fin m, q (f a).1 := by
        refine Finset.sum_bij (fun f hf => fun a => ⟨f a, (Finset.mem_filter.mp hf).2 a⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun f₁ _ f₂ _ h => funext fun a => congrArg Subtype.val (congrFun h a))
          (fun g _ => ⟨fun a => (g a).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => (g a).2⟩, rfl⟩)
          (fun _ _ => rfl)
    _ = (∑ i ∈ S, q i) ^ m := by
        rw [← Finset.sum_coe_sort S q, Fintype.sum_pow]

/-! ## Lemma WRK -/

/-- Layer-cake identity for `ℝ≥0∞`-valued random variables:
`∫⁻ x, f x ∂μ = ∫⁻ u in Ioi (0 : ℝ), μ {x | ENNReal.ofReal u < f x}`. -/
lemma lintegral_eq_lintegral_ofReal_lt {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ u in Set.Ioi (0 : ℝ), μ {x | ENNReal.ofReal u < f x} := by
  have hpoint : ∀ a : ℝ≥0∞,
      ∫⁻ u in Set.Ioi (0 : ℝ), ({u : ℝ | ENNReal.ofReal u < a}).indicator (fun _ => (1 : ℝ≥0∞)) u = a := by
    intro a
    rw [lintegral_indicator (measurableSet_lt ENNReal.continuous_ofReal.measurable measurable_const),
      setLIntegral_one, Measure.restrict_apply (measurableSet_lt ENNReal.continuous_ofReal.measurable measurable_const)]
    by_cases ha : a = ⊤
    · subst ha
      have heq : {u : ℝ | ENNReal.ofReal u < ⊤} ∩ Set.Ioi 0 = Set.Ioi 0 := by
        ext u; simp [ENNReal.ofReal_lt_top]
      rw [heq, Real.volume_Ioi]
    · have heq : {u : ℝ | ENNReal.ofReal u < a} ∩ Set.Ioi 0 = Set.Ioo 0 a.toReal := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ioo]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le ha).mp h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le ha).mpr h2, h1⟩
      rw [heq, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]
  calc ∫⁻ x, f x ∂μ
      = ∫⁻ x, ∫⁻ u,
          ({p : α × ℝ | ENNReal.ofReal p.2 < f p.1}).indicator (fun _ => (1 : ℝ≥0∞)) (x, u)
          ∂(volume.restrict (Set.Ioi (0 : ℝ))) ∂μ :=
        lintegral_congr fun x => (hpoint (f x)).symm
    _ = ∫⁻ u, ∫⁻ x,
          ({p : α × ℝ | ENNReal.ofReal p.2 < f p.1}).indicator (fun _ => (1 : ℝ≥0∞)) (x, u)
          ∂μ ∂(volume.restrict (Set.Ioi (0 : ℝ))) := by
        have hS : MeasurableSet {p : α × ℝ | ENNReal.ofReal p.2 < f p.1} :=
          measurableSet_lt (ENNReal.continuous_ofReal.measurable.comp measurable_snd) (hf.comp measurable_fst)
        exact lintegral_lintegral_swap
          (f := fun x u => ({p : α × ℝ | ENNReal.ofReal p.2 < f p.1}).indicator (fun _ => (1 : ℝ≥0∞)) (x, u))
          ((measurable_const.indicator hS).aemeasurable)
    _ = ∫⁻ u in Set.Ioi (0 : ℝ), μ {x | ENNReal.ofReal u < f x} :=
        lintegral_congr fun u => by
          have heq : (fun x => ({p : α × ℝ | ENNReal.ofReal p.2 < f p.1}).indicator
              (fun _ => (1 : ℝ≥0∞)) (x, u)) = ({x | ENNReal.ofReal u < f x}).indicator 1 := by
            funext x; by_cases h : ENNReal.ofReal u < f x <;> simp [h]
          rw [heq, lintegral_indicator_one (measurableSet_lt measurable_const hf)]

/-- Work-conservation bound for any policy and any truncation threshold `t ≥ 0`:
`∑_{j : S_j ≤ s} min(P_j, t) ≤ m * (s + t)`. -/
lemma work_conservation_trunc {m n : ℕ} (hm : 0 < m) (π : Policy m n)
    (x : π.Ξ × (Fin n → ℝ≥0)) (s t : ℝ≥0∞) (hs : s ≠ ⊤) :
    ∑ j ∈ Finset.univ.filter (fun j => π.startTime hm x j ≤ s), min (x.2 j : ℝ≥0∞) t ≤
      (m : ℝ≥0∞) * (s + t) := by
  have hv := Valid.exec hm (π.decide x.1) x.2
  have hpart : ∑ j ∈ Finset.univ.filter (fun j => π.startTime hm x j ≤ s), min (x.2 j : ℝ≥0∞) t =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => π.startTime hm x j ≤ s ∧ (π.exec hm x).mach j = i),
        min (x.2 j : ℝ≥0∞) t := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := (π.exec hm x).mach) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; ext j; simp
  rw [hpart]
  calc ∑ i : Fin m, _ ≤ ∑ _i : Fin m, (s + t) := Finset.sum_le_sum fun i _ => by
        let J := Finset.univ.filter fun j => π.startTime hm x j ≤ s ∧ (π.exec hm x).mach j = i
        by_cases hJ : J = ∅
        · rw [show (Finset.univ.filter fun j => π.startTime hm x j ≤ s ∧ (π.exec hm x).mach j = i) = ∅ from hJ]
          simp
        · obtain ⟨jmax, hjmax, hmax⟩ := Finset.exists_max_image J (π.exec hm x).rank
            (Finset.nonempty_iff_ne_empty.mpr hJ)
          have hfin_ne : ∀ j ∈ J, (π.exec hm x).rank j ≠ 0 := fun j hj => by
            have hsj := (Finset.mem_filter.mp hj).2.1
            intro h0; have := (hv.start_eq_top_iff j).mpr h0
            change (State.exec hm (π.decide x.1) x.2).start j ≤ s at hsj
            rw [this] at hsj
            exact hs (top_le_iff.mp hsj)
          let K := J.erase jmax
          have hsumK : ∑ j ∈ K, (x.2 j : ℝ≥0∞) ≤ s := by
            refine sum_durations_le_of_ordered (π.exec hm x).start x.2 (π.exec hm x).rank K s ?_ ?_ ?_
            · intro j hj
              have hjJ := (Finset.mem_erase.mp hj).2
              have hne := (Finset.mem_erase.mp hj).1
              have hlt : (π.exec hm x).rank j < (π.exec hm x).rank jmax :=
                lt_of_le_of_ne (hmax j hjJ) fun heq => hne (hv.rank_inj j jmax (hfin_ne j hjJ) heq)
              have hdis := hv.mach_disj j jmax hne (hfin_ne j hjJ) (hfin_ne jmax hjmax)
                ((Finset.mem_filter.mp hjJ).2.2.trans (Finset.mem_filter.mp hjmax).2.2.symm) hlt
              change (State.exec hm (π.decide x.1) x.2).start j + (x.2 j : ℝ≥0∞) ≤ s
              rw [← hv.finish_eq j]
              exact le_trans hdis (Finset.mem_filter.mp hjmax).2.1
            · intro j₁ hj₁ j₂ hj₂ hlt
              have hj₁J := (Finset.mem_erase.mp hj₁).2
              have hj₂J := (Finset.mem_erase.mp hj₂).2
              change (State.exec hm (π.decide x.1) x.2).start j₁ + (x.2 j₁ : ℝ≥0∞) ≤
                (State.exec hm (π.decide x.1) x.2).start j₂
              rw [← hv.finish_eq j₁]
              exact hv.mach_disj j₁ j₂ (fun h => ne_of_lt hlt (by rw [h]))
                (hfin_ne j₁ hj₁J) (hfin_ne j₂ hj₂J)
                ((Finset.mem_filter.mp hj₁J).2.2.trans (Finset.mem_filter.mp hj₂J).2.2.symm) hlt
            · intro j₁ hj₁ j₂ hj₂ hne heq
              exact hne (hv.rank_inj j₁ j₂ (hfin_ne j₁ (Finset.mem_erase.mp hj₁).2) heq)
          calc ∑ j ∈ J, min (x.2 j : ℝ≥0∞) t
              = min (x.2 jmax : ℝ≥0∞) t + ∑ j ∈ K, min (x.2 j : ℝ≥0∞) t :=
                (Finset.add_sum_erase J _ hjmax).symm
            _ ≤ t + ∑ j ∈ K, (x.2 j : ℝ≥0∞) :=
                add_le_add (min_le_right _ _) (Finset.sum_le_sum fun _ _ => min_le_left _ _)
            _ ≤ t + s := add_le_add le_rfl hsumK
            _ = s + t := add_comm _ _
    _ = (m : ℝ≥0∞) * (s + t) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- **Lemma WRK**: `cW m * (∫_0^{t*} Q)^2 ≤ OPT(I.eqRatio)`. -/
theorem wrk_OPT_bound {m n : ℕ} (hm : 2 ≤ m) (I : Instance n)
    (ht0 : 0 ≤ I.tstar)
    (hQgt1 : ∀ u, 0 ≤ u → u < I.tstar → 1 < I.Q u)
    (hQint : IntegrableOn I.Q (Set.Ioi 0))
    (htrunc : ∀ j, ∫⁻ y, min (y : ℝ≥0∞) (ENNReal.ofReal I.tstar) ∂(I.law j) =
      ∫⁻ u in Set.Ioc (0 : ℝ) I.tstar, ENNReal.ofReal (I.tailProb j u)) :
    cW m * (∫ u in (0 : ℝ)..I.tstar, I.Q u) ^ 2 ≤
      (OPT m n (by omega : 0 < m) I.eqRatio).toReal := by
  have hm0 : 0 < m := by omega
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  set tstar := I.tstar
  set G' := ∫ u in (0 : ℝ)..tstar, I.Q u
  set O := (OPT m n hm0 I.eqRatio).toReal
  have hG'0 : 0 ≤ G' := intervalIntegral.integral_nonneg ht0 fun u _ => I.Q_nonneg u
  have hO_eq : OPT m n hm0 I.eqRatio = ENNReal.ofReal O :=
    (ENNReal.ofReal_toReal (OPT_lt_top hm0 I.eqRatio).ne).symm
  by_cases hbig : 2 * (m : ℝ) * tstar ≤ G'
  · -- Case 1: G' ≥ 2m t*. Apply truncated work conservation, start/size independence and Tonelli.
    have hcost_ge : ∀ π : Policy m n, ENNReal.ofReal (G' ^ 2 / (8 * (m : ℝ))) ≤
        π.cost hm0 I.eqRatio := by
      intro π
      let μ' : Fin n → ℝ≥0∞ := fun j => ∫⁻ y, min (y : ℝ≥0∞) (ENNReal.ofReal tstar) ∂(I.law j)
      have hμ'_le : ∀ j, μ' j ≤ I.meanE j := fun j => lintegral_mono fun _ => min_le_left _ _
      have hsum_μ' : ∑ j : Fin n, μ' j = ENNReal.ofReal G' := by
        simp_rw [μ', htrunc]
        rw [← lintegral_finset_sum_enn (f := fun j u => ENNReal.ofReal (I.tailProb j u)) _ fun j _ =>
          ENNReal.measurable_ofReal.comp ((I.tailProb_antitone j).measurable)]
        have heq_sum : (fun u => ∑ j : Fin n, ENNReal.ofReal (I.tailProb j u)) =
            fun u => ENNReal.ofReal (I.Q u) := by
          funext u; rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => I.tailProb_nonneg j u]; rfl
        rw [heq_sum]
        rw [← ofReal_integral_eq_lintegral_ofReal (hQint.mono_set Ioc_subset_Ioi_self)
          (Filter.Eventually.of_forall fun u => I.Q_nonneg u)]
        congr 1; exact (intervalIntegral.integral_of_le ht0).symm
      -- For every finite s ≥ 0, E[∑_{S_j > s} μ'_j] ≥ G' - m*(s + t*)
      have htail_ge : ∀ s : ℝ, 0 ≤ s →
          ENNReal.ofReal (G' - (m : ℝ) * (s + tstar)) ≤
            ∑ j : Fin n, μ' j * (π.meas I.eqRatio) {x | ENNReal.ofReal s < π.startTime hm0 x j} := by
        intro s hs
        have hwork : ∑ j : Fin n, μ' j * (π.meas I.eqRatio) {x | π.startTime hm0 x j ≤ ENNReal.ofReal s} ≤
            ENNReal.ofReal ((m : ℝ) * (s + tstar)) := by
          calc ∑ j : Fin n, μ' j * (π.meas I.eqRatio) {x | π.startTime hm0 x j ≤ ENNReal.ofReal s}
              = ∑ j : Fin n, ∫⁻ x in {x | π.startTime hm0 x j ≤ ENNReal.ofReal s},
                  min (x.2 j : ℝ≥0∞) (ENNReal.ofReal tstar) ∂(π.meas I.eqRatio) :=
                Finset.sum_congr rfl fun j _ => by
                  rw [mul_comm]; exact (l1_lintegral_trunc_start_le hm0 I.eqRatio π j _ _).symm
            _ = ∫⁻ x, ∑ j ∈ Finset.univ.filter (fun j => π.startTime hm0 x j ≤ ENNReal.ofReal s),
                  min (x.2 j : ℝ≥0∞) (ENNReal.ofReal tstar) ∂(π.meas I.eqRatio) := by
                simp_rw [← lintegral_indicator (measurableSet_le (π.measurable_startTime hm0 _) measurable_const)]
                rw [← lintegral_finset_sum_enn Finset.univ
                  (f := fun j x => ({x | π.startTime hm0 x j ≤ ENNReal.ofReal s}).indicator
                    (fun x => min (x.2 j : ℝ≥0∞) (ENNReal.ofReal tstar)) x) fun j _ =>
                  ((ENNReal.continuous_coe.measurable.comp ((measurable_pi_apply j).comp measurable_snd)).min
                    measurable_const).indicator (measurableSet_le (π.measurable_startTime hm0 j) measurable_const)]
                refine lintegral_congr fun x => ?_
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
                by_cases h : π.startTime hm0 x j ≤ ENNReal.ofReal s <;> simp [h]
            _ ≤ ∫⁻ _, (m : ℝ≥0∞) * (ENNReal.ofReal s + ENNReal.ofReal tstar) ∂(π.meas I.eqRatio) :=
                lintegral_mono fun x =>
                  work_conservation_trunc hm0 π x (ENNReal.ofReal s) (ENNReal.ofReal tstar) ENNReal.ofReal_ne_top
            _ = ENNReal.ofReal ((m : ℝ) * (s + tstar)) := by
                rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_add hs ht0,
                  ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        have hsum_split :
            (∑ j : Fin n, μ' j * (π.meas I.eqRatio) {x | π.startTime hm0 x j ≤ ENNReal.ofReal s}) +
            (∑ j : Fin n, μ' j * (π.meas I.eqRatio) {x | ENNReal.ofReal s < π.startTime hm0 x j}) =
            ENNReal.ofReal G' := by
          rw [← Finset.sum_add_distrib, ← hsum_μ']
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_add]
          have hcomp : {x : π.Ξ × (Fin n → ℝ≥0) | ENNReal.ofReal s < π.startTime hm0 x j} =
              {x | π.startTime hm0 x j ≤ ENNReal.ofReal s}ᶜ := by ext x; simp [not_le]
          rw [hcomp, measure_add_measure_compl (measurableSet_le (π.measurable_startTime hm0 j) measurable_const),
            measure_univ, mul_one]
        calc ENNReal.ofReal (G' - (m : ℝ) * (s + tstar))
            = ENNReal.ofReal G' - ENNReal.ofReal ((m : ℝ) * (s + tstar)) :=
              ENNReal.ofReal_sub G' (by positivity)
          _ ≤ (∑ j, μ' j * (π.meas I.eqRatio) {x | π.startTime hm0 x j ≤ ENNReal.ofReal s} +
               ∑ j, μ' j * (π.meas I.eqRatio) {x | ENNReal.ofReal s < π.startTime hm0 x j}) -
              ∑ j, μ' j * (π.meas I.eqRatio) {x | π.startTime hm0 x j ≤ ENNReal.ofReal s} := by
                rw [hsum_split]; exact tsub_le_tsub_left hwork _
          _ = ∑ j, μ' j * (π.meas I.eqRatio) {x | ENNReal.ofReal s < π.startTime hm0 x j} :=
              ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwork)
      -- Integrate s from 0 to B := (G' - m*t*)/m using Tonelli!
      set B := (G' - (m : ℝ) * tstar) / (m : ℝ)
      have hB0 : 0 ≤ B := div_nonneg (by linarith) hm_real.le
      have hlin_int : ∫⁻ s in Set.Ioc (0 : ℝ) B, ENNReal.ofReal (G' - (m : ℝ) * (s + tstar)) =
          ENNReal.ofReal ((G' - (m : ℝ) * tstar) ^ 2 / (2 * (m : ℝ))) := by
        have hcont : ContinuousOn (fun s : ℝ => G' - (m : ℝ) * (s + tstar)) (Set.Icc 0 B) := by fun_prop
        have hnn : ∀ s ∈ Set.Ioc (0 : ℝ) B, 0 ≤ G' - (m : ℝ) * (s + tstar) := fun s hs => by
          have : (m : ℝ) * s ≤ G' - (m : ℝ) * tstar := by
            have := (le_div_iff₀ hm_real).mp hs.2; linarith
          linarith
        rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
        congr 1
        rw [← intervalIntegral.integral_of_le hB0]
        have heq : ∫ s in (0 : ℝ)..B, (G' - (m : ℝ) * (s + tstar)) =
            (G' - (m : ℝ) * tstar) * B - (m : ℝ) * (B ^ 2 / 2) := by
          have h1 : (fun s : ℝ => G' - (m : ℝ) * (s + tstar)) =
              fun s => (G' - (m : ℝ) * tstar) - (m : ℝ) * s := by funext s; ring
          have hI1 : IntervalIntegrable (fun _ : ℝ => G' - (m : ℝ) * tstar) volume 0 B :=
            intervalIntegrable_const
          have hI2 : IntervalIntegrable (fun s : ℝ => (m : ℝ) * s) volume 0 B :=
            (continuous_id.intervalIntegrable 0 B).const_mul _
          rw [h1, intervalIntegral.integral_sub hI1 hI2, intervalIntegral.integral_const,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x ^ 2 / 2)
              (f' := fun x : ℝ => x) (fun x _ => by simpa using (hasDerivAt_pow 2 x).div_const 2)
              (continuous_id.intervalIntegrable 0 B)]
          simp [smul_eq_mul]; ring
        rw [heq]; dsimp only [B]; field_simp [hm_real.ne']; ring
      have hquad : G' ^ 2 / (8 * (m : ℝ)) ≤ (G' - (m : ℝ) * tstar) ^ 2 / (2 * (m : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hhalf : G' / 2 ≤ G' - (m : ℝ) * tstar := by linarith
        have hsq : (G' / 2) ^ 2 ≤ (G' - (m : ℝ) * tstar) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hhalf 2
        nlinarith [hm_real]
      calc ENNReal.ofReal (G' ^ 2 / (8 * (m : ℝ)))
          ≤ ENNReal.ofReal ((G' - (m : ℝ) * tstar) ^ 2 / (2 * (m : ℝ))) :=
            ENNReal.ofReal_le_ofReal hquad
        _ = ∫⁻ s in Set.Ioc (0 : ℝ) B, ENNReal.ofReal (G' - (m : ℝ) * (s + tstar)) := hlin_int.symm
        _ ≤ ∫⁻ s in Set.Ioc (0 : ℝ) B, ∑ j : Fin n,
              μ' j * (π.meas I.eqRatio) {x | ENNReal.ofReal s < π.startTime hm0 x j} :=
            setLIntegral_mono' measurableSet_Ioc fun s hs => htail_ge s hs.1.le
        _ ≤ ∑ j : Fin n, μ' j * ∫⁻ s in Set.Ioi (0 : ℝ),
              (π.meas I.eqRatio) {x | ENNReal.ofReal s < π.startTime hm0 x j} := by
            rw [lintegral_finset_sum_enn
              (f := fun j s => μ' j * (π.meas I.eqRatio) {x | ENNReal.ofReal s < π.startTime hm0 x j}) _ fun j _ => by
              refine Measurable.const_mul ?_ _
              have hanti : Antitone (fun s : ℝ => (π.meas I.eqRatio) {x | ENNReal.ofReal s < π.startTime hm0 x j}) :=
                fun a b hab => measure_mono fun x hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hab) hx
              exact hanti.measurable]
            refine Finset.sum_le_sum fun j _ => ?_
            rw [lintegral_const_mul _ (Antitone.measurable fun a b hab =>
              measure_mono fun x hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hab) hx)]
            exact mul_le_mul_of_nonneg_left (MeasureTheory.lintegral_mono_set (fun s hs => hs.1)) zero_le
        _ = ∑ j : Fin n, μ' j * ∫⁻ x, π.startTime hm0 x j ∂(π.meas I.eqRatio) :=
            Finset.sum_congr rfl fun j _ => by
              rw [lintegral_eq_lintegral_ofReal_lt _ (π.measurable_startTime hm0 j)]
        _ ≤ ∑ j : Fin n, (I.eqRatio.w j : ℝ≥0∞) * ∫⁻ x, π.startTime hm0 x j ∂(π.meas I.eqRatio) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (by rw [I.eqRatio_w_coe]; exact hμ'_le j) zero_le
        _ ≤ π.cost hm0 I.eqRatio := by
            rw [policy_cost_eq_own_add_wait]; exact le_add_self
    have h1 : ENNReal.ofReal (G' ^ 2 / (8 * (m : ℝ))) ≤ OPT m n hm0 I.eqRatio :=
      le_iInf hcost_ge
    have h2 : G' ^ 2 / (8 * (m : ℝ)) ≤ O := by
      calc G' ^ 2 / (8 * (m : ℝ)) = (ENNReal.ofReal (G' ^ 2 / (8 * (m : ℝ)))).toReal :=
            (ENNReal.toReal_ofReal (by positivity)).symm
        _ ≤ O := ENNReal.toReal_mono (OPT_lt_top hm0 I.eqRatio).ne h1
    calc cW m * G' ^ 2 ≤ (1 / (8 * (m : ℝ))) * G' ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg G')
      _ = G' ^ 2 / (8 * (m : ℝ)) := by ring
      _ ≤ O := h2
  · -- Case 2: G' < 2m t*. Then t* > 0 and HSB as t ↑ t* gives cH m * t*^2 ≤ O!
    push_neg at hbig
    have ht_pos : 0 < tstar := by nlinarith
    have hHSB_ts : cH m * tstar ^ 2 ≤ O := by
      by_contra hlt; push_neg at hlt
      -- Pick t ∈ (0, t*) with O < cH m * t^2
      have hcH0 : 0 < cH m := cH_pos hm0
      have hO0 : 0 ≤ O := ENNReal.toReal_nonneg
      have hrat : Real.sqrt (O / cH m) < tstar := by
        rw [Real.sqrt_lt' ht_pos, div_lt_iff₀ hcH0]; linarith
      let t := (max 0 (Real.sqrt (O / cH m)) + tstar) / 2
      have ht_gt0 : 0 < t := by
        dsimp only [t]; linarith [le_max_left (0 : ℝ) (Real.sqrt (O / cH m)), ht_pos]
      have ht_lt : t < tstar := by
        dsimp only [t]; linarith [max_lt ht_pos hrat]
      have ht_gt_sq : Real.sqrt (O / cH m) < t := by
        dsimp only [t]; linarith [le_max_right (0 : ℝ) (Real.sqrt (O / cH m)), hrat]
      have hQ1 : min (I.Q t) 1 = 1 := min_eq_right (hQgt1 t ht_gt0.le ht_lt).le
      have hH := hsb_OPT_bound hm I ht_gt0
      rw [hQ1, one_pow, mul_one] at hH
      have hsq : O / cH m < t ^ 2 := by
        calc O / cH m = (Real.sqrt (O / cH m)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ < t ^ 2 := pow_lt_pow_left₀ ht_gt_sq (Real.sqrt_nonneg _) (by omega)
      have : O < cH m * t ^ 2 := by rwa [div_lt_iff₀ hcH0, mul_comm] at hsq
      linarith
    calc cW m * G' ^ 2 ≤ (cH m / (4 * (m : ℝ) ^ 2)) * G' ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg G')
      _ ≤ (cH m / (4 * (m : ℝ) ^ 2)) * (2 * (m : ℝ) * tstar) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG'0 hbig.le 2)
            (by have := cH_pos hm0; positivity)
      _ = cH m * tstar ^ 2 := by field_simp [hm_real.ne']; ring
      _ ≤ O := hHSB_ts

theorem wrk_for_exponent {m n : ℕ} (hm : 2 ≤ m) (I : Instance n)
    (ht0 : 0 ≤ I.tstar) (hQgt1 : ∀ u, 0 ≤ u → u < I.tstar → 1 < I.Q u)
    (hQint : IntegrableOn I.Q (Set.Ioi 0))
    (htrunc : ∀ j, ∫⁻ y, min (y : ℝ≥0∞) (ENNReal.ofReal I.tstar) ∂(I.law j) =
      ∫⁻ u in Set.Ioc (0 : ℝ) I.tstar, ENNReal.ofReal (I.tailProb j u)) :
    ∫ u in (0 : ℝ)..I.tstar, I.Q u ≤
      Real.sqrt ((OPT m n (by omega : 0 < m) I.eqRatio).toReal / cW m) := by
  have hm0 : 0 < m := by omega
  have h := wrk_OPT_bound hm I ht0 hQgt1 hQint htrunc
  rw [Real.le_sqrt (intervalIntegral.integral_nonneg ht0 fun u _ => I.Q_nonneg u)
    (div_nonneg ENNReal.toReal_nonneg (cW_pos hm0).le), le_div_iff₀ (cW_pos hm0), mul_comm]
  exact h

/-! ## Lemma BLK: Δ-free expected start-time bound under static list scheduling -/

section BLK

/-- Under non-idling static list scheduling `listDecide hm 0 ord`, at every time `u < start(ord pos)`
and on every machine `i : Fin m`, some predecessor job `k ∈ {ord l | l < pos}` is running at `u`
(`start k ≤ u < finish k`). -/
lemma listPolicy_nonidling_busy {m n : ℕ} (hm : 0 < m) (ord : Fin n ≃ Fin n)
    (p : Fin n → ℝ≥0) (pos : Fin n) {u : ℝ} (hu0 : 0 ≤ u)
    (hult : ENNReal.ofReal u < (State.exec hm (listDecide hm 0 ord) p).start (ord pos))
    (i : Fin m) :
    let s_exec := State.exec hm (listDecide hm 0 ord) p
    ∃ k ∈ Finset.univ.image (prefixEmb ord pos.1 pos.2.le),
      s_exec.mach k = i ∧
      s_exec.start k ≤ ENNReal.ofReal u ∧
      ENNReal.ofReal u < s_exec.finish k := by
  intro s_exec
  set d := listDecide hm 0 ord
  set S := Finset.univ.image (prefixEmb ord pos.1 pos.2.le)
  -- Order invariant: if `ord pos` is not yet started, only jobs in `S` have been started!
  have hprefix_inv : ∀ (s : State m n),
      (∀ l : Fin n, s.isStarted (ord l) = true → ∀ l' < l, s.isStarted (ord l') = true) →
      s.isStarted (ord pos) = false →
      ∀ j, s.isStarted j = true → j ∈ S := by
    intro s hord hno j hj
    have hl := ord.apply_symm_apply j
    have hlt : ord.symm j < pos := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt'
      · rw [← hl] at hj; rw [hj] at hno; exact Bool.noConfusion hno
      · have := hord (ord.symm j) (by rwa [hl]) pos hlt'
        rw [this] at hno; exact Bool.noConfusion hno
    exact Finset.mem_image.mpr ⟨⟨(ord.symm j).1, hlt⟩, Finset.mem_univ _, by
      change ord ⟨(ord.symm j).1, _⟩ = j; exact hl⟩
  have hmain : ∀ (r : ℕ) (s : State m n), Valid p s →
      (∀ l : Fin n, s.isStarted (ord l) = true → ∀ l' < l, s.isStarted (ord l') = true) →
      (∃ rem, State.run d p rem s = s_exec) →
      s.t ≤ ENNReal.ofReal u → ENNReal.ofReal u < (State.run d p r s).t →
      ∃ k ∈ S, s_exec.mach k = i ∧ s_exec.start k ≤ ENNReal.ofReal u ∧ ENNReal.ofReal u < s_exec.finish k := by
    intro r; induction r with
    | zero => intro _ _ _ _ h1 h2; exact absurd h1 (not_le_of_gt h2)
    | succ r ih =>
      intro s hv hord ⟨rem, hrem⟩ hle hlt
      have ht_ne : s.t ≠ ⊤ := (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
      have hord_step : ∀ l : Fin n, (s.step d p).isStarted (ord l) = true →
          ∀ l' < l, (s.step d p).isStarted (ord l') = true := by
        intro l hl l' hlt'
        unfold State.step at hl ⊢; dsimp only at hl ⊢
        split_ifs at hl ⊢ with h1 h2 h3 h4 h5
        · exact hord l hl l' hlt'
        · have hfu : firstUnstarted ord s.toObs = some ⟨_, h3⟩ := by
            have hd_t : (d s.toObs).1 = true := h2
            cases hfv : firstUnstarted ord s.toObs with
            | none => exfalso; simp [d, listDecide, hfv] at hd_t
            | some j₀ =>
              by_cases hany : (List.finRange m).any (obsIsFree s.toObs) = true
              · have heq_d : d s.toObs = (true, 0, j₀.castSucc, firstFree hm s.toObs) := by
                  simp only [d, listDecide, hfv, if_pos hany]
                have hval : j₀.1 = (d s.toObs).2.2.1.1 := by rw [heq_d]; rfl
                exact congrArg some (Fin.ext hval)
              · exfalso; simp [d, listDecide, hfv, hany] at hd_t
          have hpre_all : ∀ a : Fin n, a < ord.symm ⟨_, h3⟩ → s.isStarted (ord a) = true := by
            intro a ha
            obtain ⟨_, xs, ys, hsp, hno⟩ := List.find?_eq_some_iff_append.mp hfu
            have hidx : ord a ∈ xs := by
              have hlen : xs.length = (ord.symm ⟨_, h3⟩).1 := by
                have hxs_lt : xs.length < n := by
                  have := congrArg List.length hsp; simp at this; omega
                have hget_xs : ((List.finRange n).map ord)[xs.length]'(by simp [hxs_lt]) = ⟨_, h3⟩ := by
                  have hget_congr : ∀ {l1 l2 : List (Fin n)} (_ : l1 = l2) {k : ℕ} (hk : k < l1.length),
                      l1[k] = l2[k]'(‹l1 = l2› ▸ hk) := by rintro _ _ rfl _ _; rfl
                  have := hget_congr hsp (by simp only [List.length_map, List.length_finRange]; exact hxs_lt)
                  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at this
                  exact this
                simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk] at hget_xs
                have := congrArg ord.symm hget_xs
                rw [ord.symm_apply_apply] at this
                exact congrArg Fin.val this
              have hget' : (xs ++ ⟨_, h3⟩ :: ys)[a.1]'(by rw [← hsp]; simp) = ord a := by
                have hget_congr : ∀ {l1 l2 : List (Fin n)} (_ : l1 = l2) {k : ℕ} (hk : k < l1.length),
                    l1[k] = l2[k]'(‹l1 = l2› ▸ hk) := by rintro _ _ rfl _ _; rfl
                have := hget_congr hsp (by simp only [List.length_map, List.length_finRange]; exact a.2)
                simpa [List.getElem_map, List.getElem_finRange] using this.symm
              rw [← hget', List.getElem_append_left (by omega)]; exact List.getElem_mem _
            have hf := hno (ord a) hidx
            simp only [State.toObs, Bool.not_eq_true', decide_eq_false_iff_not] at hf
            exact (State.isStarted_iff s (ord a)).mpr (by intro h0; simp [h0] at hf)
          by_cases heql : ord l = ⟨_, h3⟩
          · have hlt_symm : l' < ord.symm ⟨_, h3⟩ := by
              rw [← heql, ord.symm_apply_apply]; exact hlt'
            have hst' := hpre_all l' hlt_symm
            have hne' : ord l' ≠ ⟨_, h3⟩ := fun he => ne_of_lt hlt' (ord.injective (he.trans heql.symm))
            simpa [State.isStarted, State.startJob, Function.update_of_ne hne'] using hst'
          · have hl_old : s.isStarted (ord l) = true := by
              simpa [State.isStarted, State.startJob, Function.update_of_ne heql] using hl
            have hst' := hord l hl_old l' hlt'
            by_cases hne' : ord l' = ⟨_, h3⟩
            · simp only [State.isStarted, State.startJob, hne', Function.update_self, decide_eq_true_eq]
              intro h0
              have hc : s.startedCount < n := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h4; exact h4.2
              exact absurd (congrArg Fin.val h0)
                (Nat.pos_iff_ne_zero.mp (Nat.lt_min.mpr ⟨Nat.succ_pos _, by omega⟩))
            · simpa [State.isStarted, State.startJob, Function.update_of_ne hne'] using hst'
        · have hw := State.waitStep_fields s; simp only [State.isStarted, hw.2.1] at hl ⊢; exact hord l hl l' hlt'
        · have hw := State.waitStep_fields s; simp only [State.isStarted, hw.2.1] at hl ⊢; exact hord l hl l' hlt'
        · have hw := State.waitStep_fields s; simp only [State.isStarted, hw.2.1] at hl ⊢; exact hord l hl l' hlt'
        · have hw := State.waitStep_fields s; simp only [State.isStarted, hw.2.1] at hl ⊢; exact hord l hl l' hlt'
      have hrem_step : ∃ rem', State.run d p rem' (s.step d p) = s_exec := by
        cases rem with
        | zero =>
          have := State.exec_halt hm d p
          change s = s_exec at hrem; rw [hrem] at ht_ne; exact absurd this ht_ne
        | succ rem' => exact ⟨rem', hrem⟩
      by_cases hmid : ENNReal.ofReal u < (s.step d p).t
      · have hw : s.step d p = s.waitStep := by
          unfold State.step at hmid ⊢; dsimp only at hmid ⊢
          rw [if_neg ht_ne] at hmid ⊢
          split_ifs at hmid ⊢ with hd hjn hok hτlt <;> try rfl
          have hd0 : (d s.toObs).2.1 = 0 := by
            cases hf : firstUnstarted ord s.toObs with
            | none => exfalso; simp [d, listDecide, hf] at hd
            | some j₀ =>
              by_cases hany : (List.finRange m).any (obsIsFree s.toObs) = true
              · simp [d, listDecide, hf, hany]
              · exfalso; simp [d, listDecide, hf, hany] at hd
          rw [hd0, ENNReal.coe_zero, max_eq_left zero_le] at hmid
          exact absurd hle (not_le_of_gt hmid)
        have hnc_gt : ENNReal.ofReal u < s.nextComp := by
          rw [hw] at hmid
          have : s.waitStep.t = s.nextComp := by unfold State.waitStep; dsimp only; split_ifs with h <;> simp [h, State.advanceTo]
          rwa [this] at hmid
        have hpos_unstarted : s.isStarted (ord pos) = false := by
          by_contra hst; simp only [Bool.not_eq_false] at hst
          have hpres := run_preserves_started_data d p rem s hv (ord pos) hst
          rw [hrem] at hpres
          have hle_exec : s_exec.start (ord pos) ≤ ENNReal.ofReal u :=
            hpres.2.2.1.trans_le (le_trans (hv.start_le_t _ ((State.isStarted_iff s _).mp hst)) hle)
          exact not_lt_of_ge hle_exec hult
        have hfu_some : ∃ j₀, firstUnstarted ord s.toObs = some j₀ := by
          cases hf : firstUnstarted ord s.toObs with
          | some j₀ => exact ⟨j₀, rfl⟩
          | none =>
            have hnone := List.find?_eq_none.mp hf (ord pos) (List.mem_map.mpr ⟨pos, List.mem_finRange pos, rfl⟩)
            have hr0 : s.rank (ord pos) = 0 := not_not.mp ((State.isStarted_iff s _).not.mp (by simp [hpos_unstarted]))
            exact absurd (decide_eq_true (show (s.toObs.2 (ord pos)).1 = 0 by simp [State.toObs, hr0])) hnone
        obtain ⟨j₀, hj₀⟩ := hfu_some
        have hi_busy : s.isFree i = false := by
          by_contra hfree; simp only [Bool.not_eq_false] at hfree
          have hobs_free : obsIsFree s.toObs i = true := by
            unfold obsIsFree; unfold State.isFree at hfree
            simp only [List.all_eq_true] at hfree ⊢
            intro j _; have hj := hfree j (List.mem_finRange j)
            rw [State.isRunning, State.isStarted] at hj; dsimp only [State.toObs]
            by_cases hr0 : s.rank j = 0
            · simp [hr0]
            · by_cases hd1 : s.done j = true
              · simp [hd1]
              · exact hj
          have hany : (List.finRange m).any (obsIsFree s.toObs) = true :=
            List.any_eq_true.mpr ⟨i, List.mem_finRange i, hobs_free⟩
          set i₀ := firstFree hm s.toObs
          have hff_spec : ∀ (free : Fin m → Bool) (l : List (Fin m)) (best : Fin m),
              l.any free = true → free (firstFreeAux free best l) = true := fun free l => by
            induction l with
            | nil => intro _ h; simp at h
            | cons a as ih =>
              intro best h; unfold firstFreeAux
              by_cases ha : free a = true
              · rw [if_pos ha]; exact ha
              · rw [if_neg ha]; simp only [List.any_cons, ha, Bool.false_or] at h; exact ih best h
          have hobs_i₀ : obsIsFree s.toObs i₀ = true :=
            hff_spec (obsIsFree s.toObs) (List.finRange m) ⟨0, hm⟩ hany
          have hnot_j₀ : s.isStarted j₀ = false := by
            have hdec : Decidable.decide ((s.toObs.2 j₀).1 = 0) = true :=
              @List.find?_some _ (fun j => Decidable.decide ((s.toObs.2 j).1 = 0)) j₀ ((List.finRange n).map ord) hj₀
            have hr0 : s.rank j₀ = 0 := Fin.ext (of_decide_eq_true hdec)
            simp [State.isStarted, hr0]
          have hfree_i₀ : s.isFree i₀ = true := by
            unfold obsIsFree at hobs_i₀; unfold State.isFree
            simp only [List.all_eq_true] at hobs_i₀ ⊢
            intro j _; rw [State.isRunning, State.isStarted]
            have hj := hobs_i₀ j (List.mem_finRange j); dsimp only [State.toObs] at hj
            by_cases hr0 : s.rank j = 0
            · simp [hr0]
            · by_cases hd1 : s.done j = true
              · simp [hd1]
              · exact hj
          have hcnt_lt : s.startedCount < n := by
            have := Finset.card_lt_card (s := s.startedSet) (t := Finset.univ)
              (Finset.ssubset_univ_iff.mpr fun heq => by
                have := (State.mem_startedSet_iff s j₀).mp (heq ▸ Finset.mem_univ j₀)
                exact (State.isStarted_iff s j₀).not.mp (by simp [hnot_j₀]) this)
            rw [Finset.card_univ, Fintype.card_fin, valid_startedSet_card hv] at this; exact this
          have hst_start : s.step d p = s.startJob p s.t j₀ i₀ := by
            unfold State.step; dsimp only; rw [if_neg ht_ne]
            have hds : d s.toObs = (true, 0, j₀.castSucc, i₀) := by simp [d, listDecide, hj₀, hany, i₀]
            rw [hds]; dsimp only
            rw [if_pos rfl, Fin.val_castSucc, dif_pos j₀.isLt, ENNReal.coe_zero, max_eq_left zero_le,
              if_pos (by simp [hnot_j₀, hfree_i₀, hcnt_lt]), if_pos (hv.t_lt_nextComp ht_ne)]
          rw [hst_start] at hmid
          exact not_lt_of_ge hle hmid
        unfold State.isFree at hi_busy
        simp only [List.all_eq_false, List.mem_finRange, true_and] at hi_busy
        obtain ⟨k, hk⟩ := hi_busy
        have hk_st : s.isStarted k = true := by
          by_contra hns; simp only [Bool.not_eq_true] at hns; simp [State.isRunning, hns] at hk
        have hk_nd : s.done k = false := by
          by_contra hd; simp only [Bool.not_eq_false] at hd; simp [State.isRunning, hd] at hk
        have hk_m : s.mach k = i := by
          by_contra hnm; simp [State.isRunning, hk_st, hk_nd, hnm] at hk
        have hk_mem : k ∈ S := hprefix_inv s hord hpos_unstarted k hk_st
        have hpres := run_preserves_started_data d p rem s hv k hk_st
        rw [hrem] at hpres
        refine ⟨k, hk_mem, hpres.2.1.trans hk_m,
          hpres.2.2.1.trans_le (le_trans (hv.start_le_t k ((State.isStarted_iff s k).mp hk_st)) hle),
          hpres.2.2.2 ▸ lt_of_lt_of_le hnc_gt (nextComp_le_finish_of_running hk_st hk_nd)⟩
      · push Not at hmid
        exact ih (s.step d p) hv.step hord_step hrem_step hmid hlt
  have hhalt : ENNReal.ofReal u < (State.exec hm d p).t := by
    rw [State.exec_halt hm d p]; exact ENNReal.ofReal_lt_top
  exact hmain (2 * n + 1) (State.init hm) (State.valid_init hm p)
    (fun _ h => by simp [State.isStarted, State.init] at h)
    ⟨2 * n + 1, rfl⟩ zero_le hhalt

/-- Tail-integral envelope bound: if `Q(u) ≤ 1` and `cH m * u^2 * Q(u)^(m+1) ≤ O` for `u > 0`,
then `∫_{(t*, ∞)} Q(u)^m du ≤ (2m / (m - 1)) * √(O / cH m)`. -/
lemma blk_envelope_integral {m : ℕ} (hm : 2 ≤ m) {Q : ℝ → ℝ} {tstar O : ℝ}
    (ht0 : 0 ≤ tstar) (hO0 : 0 ≤ O)
    (hQnn : ∀ u, 0 ≤ Q u) (hQanti : Antitone Q)
    (hQle1 : ∀ u, tstar ≤ u → Q u ≤ 1)
    (hHSB : ∀ u, 0 < u → cH m * u ^ 2 * (min (Q u) 1) ^ (m + 1) ≤ O) :
    ∫⁻ u in Set.Ioi tstar, ENNReal.ofReal ((Q u) ^ m) ≤
      ENNReal.ofReal ((2 * (m : ℝ) / ((m : ℝ) - 1)) * Real.sqrt (O / cH m)) := by
  have hm0 : 0 < m := by omega
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcH0 : 0 < cH m := cH_pos hm0
  set M := Real.sqrt (O / cH m)
  set α : ℝ := 2 * (m : ℝ) / ((m : ℝ) + 1)
  have hα_gt1 : 1 < α := by
    change 1 < 2 * (m : ℝ) / ((m : ℝ) + 1); rw [one_lt_div (by positivity)]; linarith
  have hα_pos : 0 < α := by linarith
  have hα_sub : α - 1 = ((m : ℝ) - 1) / ((m : ℝ) + 1) := by
    change 2 * (m : ℝ) / ((m : ℝ) + 1) - 1 = _; field_simp; ring
  have hα_sub_pos : 0 < α - 1 := by linarith
  by_cases hM0 : M = 0
  · have hO_zero : O = 0 := by
      have : O / cH m = 0 := by
        have := congrArg (· ^ 2) hM0; rwa [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at this
      exact (div_eq_zero_iff.mp this).resolve_right hcH0.ne'
    have hQz : ∀ u ∈ Set.Ioi tstar, Q u = 0 := fun u hu => by
      have hu0 : 0 < u := lt_of_le_of_lt ht0 hu
      have hH := hHSB u hu0
      rw [min_eq_left (hQle1 u hu.le), hO_zero] at hH
      by_contra hne
      have hpos : 0 < Q u := lt_of_le_of_ne (hQnn u) (Ne.symm hne)
      exact not_lt_of_ge hH (by positivity)
    rw [setLIntegral_congr_fun measurableSet_Ioi fun u hu => by
      rw [hQz u hu, zero_pow hm0.ne', ENNReal.ofReal_zero]]
    simp
  · have hMpos : 0 < M := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hM0)
    have hbound : ∀ u ∈ Set.Ioi tstar,
        ENNReal.ofReal ((Q u) ^ m) ≤
          if u ≤ M then 1 else ENNReal.ofReal (M ^ α * u ^ (-α)) := fun u hu => by
      split_ifs with huM
      · rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (hQnn u) (hQle1 u hu.le))
      · push Not at huM
        have hu0 : 0 < u := lt_trans hMpos huM
        have hH := hHSB u hu0
        rw [min_eq_left (hQle1 u hu.le)] at hH
        have hpow : (Q u) ^ (m + 1) ≤ (M / u) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity), div_div]
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hQm : (Q u) ^ m ≤ M ^ α * u ^ (-α) := by
          have hr1 : ((Q u) ^ (m + 1)) ^ ((m : ℝ) / ((m : ℝ) + 1)) = (Q u) ^ m := by
            rw [← Real.rpow_natCast (Q u) (m + 1), ← Real.rpow_mul (hQnn u)]
            push_cast; rw [mul_div_cancel₀ _ (by positivity), Real.rpow_natCast]
          have hr2 : ((M / u) ^ 2) ^ ((m : ℝ) / ((m : ℝ) + 1)) = M ^ α * u ^ (-α) := by
            rw [← Real.rpow_natCast (M / u) 2, ← Real.rpow_mul (by positivity)]
            have he : (2 : ℕ) * ((m : ℝ) / ((m : ℝ) + 1)) = α := by change _ = 2 * _ / _; push_cast; ring
            rw [he, Real.div_rpow hMpos.le hu0.le, div_eq_mul_inv, Real.rpow_neg hu0.le]
          rw [← hr1, ← hr2]
          exact Real.rpow_le_rpow (pow_nonneg (hQnn u) _) hpow (by positivity)
        exact ENNReal.ofReal_le_ofReal hQm
    have hsplit : ∫⁻ u in Set.Ioi (0 : ℝ), (if u ≤ M then (1 : ℝ≥0∞) else ENNReal.ofReal (M ^ α * u ^ (-α))) =
        ENNReal.ofReal M + ENNReal.ofReal (M ^ α * (M ^ (1 - α) / (α - 1))) := by
      have hdecomp : Set.Ioi (0 : ℝ) = Set.Ioc 0 M ∪ Set.Ioi M :=
        (Set.Ioc_union_Ioi_eq_Ioi hMpos.le).symm
      rw [hdecomp, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
      congr 1
      · rw [setLIntegral_congr_fun measurableSet_Ioc fun u hu => if_pos hu.2,
          setLIntegral_one, Real.volume_Ioc, sub_zero]
      · rw [setLIntegral_congr_fun measurableSet_Ioi fun u hu => if_neg (not_le_of_gt hu)]
        have hint : IntegrableOn (fun u : ℝ => u ^ (-α)) (Set.Ioi M) :=
          integrableOn_Ioi_rpow_of_lt (by linarith) hMpos
        have hint' : IntegrableOn (fun u : ℝ => M ^ α * u ^ (-α)) (Set.Ioi M) :=
          hint.const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint'
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
            have hu0 : 0 < u := lt_trans hMpos hu; positivity)]
        congr 1
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hMpos]
        congr 1
        have h1α : 1 - α ≠ 0 := by linarith
        rw [show -α + 1 = 1 - α by ring]
        field_simp [h1α]; ring
    calc ∫⁻ u in Set.Ioi tstar, ENNReal.ofReal ((Q u) ^ m)
        ≤ ∫⁻ u in Set.Ioi tstar,
            (if u ≤ M then (1 : ℝ≥0∞) else ENNReal.ofReal (M ^ α * u ^ (-α))) :=
          setLIntegral_mono' measurableSet_Ioi hbound
      _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ),
            (if u ≤ M then (1 : ℝ≥0∞) else ENNReal.ofReal (M ^ α * u ^ (-α))) :=
          MeasureTheory.lintegral_mono_set (Set.Ioi_subset_Ioi ht0)
      _ = ENNReal.ofReal M + ENNReal.ofReal (M ^ α * (M ^ (1 - α) / (α - 1))) := hsplit
      _ = ENNReal.ofReal (M + M / (α - 1)) := by
          rw [← ENNReal.ofReal_add hMpos.le (by positivity)]; congr 1
          rw [mul_div_assoc', ← Real.rpow_add hMpos, show α + (1 - α) = 1 by ring, Real.rpow_one]
      _ ≤ ENNReal.ofReal ((2 * (m : ℝ) / ((m : ℝ) - 1)) * M) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have heq : M + M / (α - 1) = (2 * (m : ℝ) / ((m : ℝ) - 1)) * M := by
            have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
            rw [hα_sub]; field_simp [hm1]; ring
          exact heq.le

/-- **Lemma BLK**: Δ-free expected start-time bound under static list scheduling of `I.eqRatio`. -/
theorem blk_start_bound {m n : ℕ} (hm : 2 ≤ m) (I : Instance n) (ord : Fin n ≃ Fin n)
    (j : Fin n) :
    (∫⁻ x, (staticListPolicy (by omega : 0 < m) ord).startTime (by omega : 0 < m) x j
      ∂((staticListPolicy (by omega : 0 < m) ord).meas I.eqRatio)).toReal ≤
      CB m * Real.sqrt (OPT m n (by omega : 0 < m) I.eqRatio).toReal := by
  have hm0 : 0 < m := by omega
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set pos := ord.symm j
  have hj_eq : ord pos = j := ord.apply_symm_apply j
  let emb : Fin pos.1 ↪ Fin n := prefixEmb ord pos.1 pos.2.le
  let I_S : Instance pos.1 := subInstance I emb
  let S : Finset (Fin n) := Finset.univ.image emb
  set tstar_S := I_S.tstar
  have ht0 : 0 ≤ tstar_S := tstar_nonneg I_S
  have hS_inj : Function.Injective emb := emb.injective
  -- Pathwise start-time bound on `S_j = (exec.start j).toReal`
  have hpath : ∀ p : Fin n → ℝ≥0,
      (State.exec hm0 (listDecide hm0 0 ord) p).start j ≤
        (∑ k : Fin pos.1, min (p (emb k) : ℝ≥0∞) (ENNReal.ofReal tstar_S)) +
        ∑ T ∈ ((Finset.univ : Finset (Fin pos.1)).powersetCard m).attach,
          ENNReal.ofReal (T.1.inf' (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp T.2).2]; omega))
            (fun k => (p (emb k) : ℝ)) - tstar_S) := by
    intro p
    -- Cleaner: rewrite `∑ T ∈ powersetCard m` using `Finset.sum_attach`!
    set s_exec := State.exec hm0 (listDecide hm0 0 ord) p
    have hSj_lt : s_exec.start j < ⊤ := listPolicy_all_started hm0 0 ord p j
    set Sj := (s_exec.start j).toReal
    have hSj_eq : s_exec.start j = ENNReal.ofReal Sj := (ENNReal.ofReal_toReal hSj_lt.ne).symm
    let B₁ : Set ℝ := ⋃ k : Fin pos.1,
      Set.Ico (s_exec.start (emb k)).toReal ((s_exec.start (emb k)).toReal + min (p (emb k) : ℝ) tstar_S)
    let B₂ : Set ℝ := ⋃ T ∈ (Finset.univ : Finset (Fin pos.1)).powersetCard m,
      if hne : T.Nonempty then
        let sT := T.sup' hne (fun k => (s_exec.start (emb k)).toReal)
        let wT := T.inf' hne (fun k => (p (emb k) : ℝ))
        Set.Ico (sT + tstar_S) (sT + wT)
      else ∅
    have hcov : Set.Ico (0 : ℝ) Sj ⊆ B₁ ∪ B₂ := by
      intro u ⟨hu0, hult⟩
      have hu_lt : ENNReal.ofReal u < s_exec.start j := by
        rw [hSj_eq]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu0).mpr hult
      rw [← hj_eq] at hu_lt
      have hbusy : ∀ a : Fin m, ∃ k ∈ S,
          s_exec.mach k = a ∧ s_exec.start k ≤ ENNReal.ofReal u ∧ ENNReal.ofReal u < s_exec.finish k :=
        fun a => listPolicy_nonidling_busy hm0 ord p pos hu0 hu_lt a
      choose fJob hfS hfm hfst hffn using hbusy
      have hf_inj : Function.Injective fJob := fun a b hab => by
        rw [← hfm a, ← hfm b, hab]
      choose fIdx hfIdx using fun a : Fin m => Finset.mem_image.mp (hfS a)
      have hfi_inj : Function.Injective fIdx := fun a b hab =>
        hf_inj (by rw [← (hfIdx a).2, ← (hfIdx b).2, hab])
      by_cases hsmall : ∃ a : Fin m, u - (s_exec.start (fJob a)).toReal < tstar_S
      · left; obtain ⟨a, ha⟩ := hsmall
        refine Set.mem_iUnion.mpr ⟨fIdx a, ?_⟩
        have hkeq := (hfIdx a).2
        have hst_lt : s_exec.start (emb (fIdx a)) < ⊤ := by
          rw [hkeq]; exact lt_of_le_of_lt (hfst a) ENNReal.ofReal_lt_top
        have hfn_eq : s_exec.finish (emb (fIdx a)) = s_exec.start (emb (fIdx a)) + (p (emb (fIdx a)) : ℝ≥0∞) :=
          (Valid.exec hm0 (listDecide hm0 0 ord) p).finish_eq _
        have hst_le : (s_exec.start (emb (fIdx a))).toReal ≤ u := by
          rw [← ENNReal.toReal_ofReal hu0]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkeq ▸ hfst a)
        have hlt_p : u < (s_exec.start (emb (fIdx a))).toReal + (p (emb (fIdx a)) : ℝ) := by
          have h1 : ENNReal.ofReal u < ENNReal.ofReal ((s_exec.start (emb (fIdx a))).toReal + (p (emb (fIdx a)) : ℝ)) := by
            rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (p _).coe_nonneg,
              ENNReal.ofReal_toReal hst_lt.ne, ENNReal.ofReal_coe_nnreal, ← hfn_eq, hkeq]
            exact hffn a
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu0).mp h1
        exact ⟨hst_le, by rw [add_min]; exact lt_min hlt_p (by rw [hkeq]; linarith)⟩
      · right; push Not at hsmall
        let T : Finset (Fin pos.1) := Finset.univ.image fIdx
        have hTcard : T.card = m := by rw [Finset.card_image_of_injective _ hfi_inj, Finset.card_univ, Fintype.card_fin]
        have hTmem : T ∈ (Finset.univ : Finset (Fin pos.1)).powersetCard m :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩
        have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hTcard]; omega)
        refine Set.mem_biUnion hTmem ?_
        rw [dif_pos hTne]; dsimp only
        refine ⟨?_, ?_⟩
        · have hsT : T.sup' hTne (fun k => (s_exec.start (emb k)).toReal) + tstar_S ≤ u := by
            have hsup : T.sup' hTne (fun k => (s_exec.start (emb k)).toReal) ≤ u - tstar_S :=
              Finset.sup'_le hTne (fun k => (s_exec.start (emb k)).toReal) fun k hk => by
                obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hk
                rw [(hfIdx a).2]; linarith [hsmall a]
            linarith
          exact hsT
        · have hsT_ge : ∀ a : Fin m, (s_exec.start (fJob a)).toReal ≤
              T.sup' hTne (fun k => (s_exec.start (emb k)).toReal) := fun a => by
            rw [← (hfIdx a).2]
            exact Finset.le_sup' (fun k => (s_exec.start (emb k)).toReal)
              (Finset.mem_image_of_mem fIdx (Finset.mem_univ a))
          have hw_gt : u - T.sup' hTne (fun k => (s_exec.start (emb k)).toReal) <
              T.inf' hTne (fun k => (p (emb k) : ℝ)) := by
            rw [Finset.lt_inf'_iff]; intro k hk
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hk
            have hkeq := (hfIdx a).2
            have hst_lt : s_exec.start (emb (fIdx a)) < ⊤ := by
              rw [hkeq]; exact lt_of_le_of_lt (hfst a) ENNReal.ofReal_lt_top
            have h1 : ENNReal.ofReal u < ENNReal.ofReal ((s_exec.start (emb (fIdx a))).toReal + (p (emb (fIdx a)) : ℝ)) := by
              rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (p _).coe_nonneg,
                ENNReal.ofReal_toReal hst_lt.ne, ENNReal.ofReal_coe_nnreal,
                ← (Valid.exec hm0 (listDecide hm0 0 ord) p).finish_eq _, hkeq]
              exact hffn a
            have hlt_p := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu0).mp h1
            linarith [hsT_ge a, congrArg (fun z => (s_exec.start z).toReal) hkeq]
          linarith
    have hvol := measure_mono hcov (μ := volume)
    calc s_exec.start j = ENNReal.ofReal Sj := hSj_eq
      _ = volume (Set.Ico (0 : ℝ) Sj) := by rw [Real.volume_Ico, sub_zero]
      _ ≤ volume (B₁ ∪ B₂) := hvol
      _ ≤ volume B₁ + volume B₂ := measure_union_le _ _
      _ ≤ (∑ k : Fin pos.1, min (p (emb k) : ℝ≥0∞) (ENNReal.ofReal tstar_S)) +
          ∑ T ∈ ((Finset.univ : Finset (Fin pos.1)).powersetCard m).attach,
            ENNReal.ofReal (T.1.inf' (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp T.2).2]; omega))
              (fun k => (p (emb k) : ℝ)) - tstar_S) := by
          refine add_le_add ?_ ?_
          · calc volume B₁
                ≤ ∑ k : Fin pos.1, volume (Set.Ico (s_exec.start (emb k)).toReal
                    ((s_exec.start (emb k)).toReal + min (p (emb k) : ℝ) tstar_S)) :=
                  measure_iUnion_fintype_le _ _
              _ = ∑ k : Fin pos.1, min (p (emb k) : ℝ≥0∞) (ENNReal.ofReal tstar_S) :=
                  Finset.sum_congr rfl fun k _ => by
                    rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_min, ENNReal.ofReal_coe_nnreal]
          · calc volume B₂
                ≤ ∑ T ∈ (Finset.univ : Finset (Fin pos.1)).powersetCard m,
                    volume (if hne : T.Nonempty then
                      let sT := T.sup' hne (fun k => (s_exec.start (emb k)).toReal)
                      let wT := T.inf' hne (fun k => (p (emb k) : ℝ))
                      Set.Ico (sT + tstar_S) (sT + wT) else ∅) :=
                  measure_biUnion_finset_le _ _
              _ = _ := by
                  rw [← Finset.sum_attach]
                  refine Finset.sum_congr rfl fun T _ => ?_
                  have hne : T.1.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp T.2).2]; omega)
                  rw [dif_pos hne]; dsimp only
                  rw [Real.volume_Ico]; congr 1; ring
  -- Integrate `hpath` over `I_S.P` using coordinate marginalization + `elem_symm_le_pow_div_factorial`!
  let μ_full := (staticListPolicy hm0 ord).meas I.eqRatio
  let μ_S := I_S.P
  have hterm1 : ∫⁻ x, (∑ k : Fin pos.1, min (x.2 (emb k) : ℝ≥0∞) (ENNReal.ofReal tstar_S)) ∂μ_full =
      ∫⁻ u in Set.Ioc (0 : ℝ) tstar_S, ENNReal.ofReal (I_S.Q u) := by
    refine (lintegral_finset_sum_enn Finset.univ
      (f := fun k (x : (staticListPolicy hm0 ord).Ξ × (Fin n → ℝ≥0)) =>
        min (x.2 (emb k) : ℝ≥0∞) (ENNReal.ofReal tstar_S))
      fun k _ => (ENNReal.continuous_coe.measurable.comp ((measurable_pi_apply (emb k)).comp measurable_snd)).min
        measurable_const).trans ?_
    have heq_k : ∀ k : Fin pos.1,
        ∫⁻ x, min (x.2 (emb k) : ℝ≥0∞) (ENNReal.ofReal tstar_S) ∂μ_full =
          ∫⁻ u in Set.Ioc (0 : ℝ) tstar_S, ENNReal.ofReal (I_S.tailProb k u) := fun k => by
      change ∫⁻ x, min (x.2 (emb k) : ℝ≥0∞) (ENNReal.ofReal tstar_S) ∂((Measure.dirac ()).prod (Measure.pi I.law)) = _
      rw [lintegral_prod_pi_coord _ I.law (emb k) (ENNReal.continuous_coe.measurable.min measurable_const)]
      exact lintegral_trunc_eq_tailProb I_S k ht0
    simp_rw [heq_k]
    rw [← lintegral_finset_sum_enn Finset.univ (f := fun k u => ENNReal.ofReal (I_S.tailProb k u))
      fun k _ => ENNReal.measurable_ofReal.comp (I_S.tailProb_antitone k).measurable]
    exact lintegral_congr fun u => (ENNReal.ofReal_sum_of_nonneg fun k _ => I_S.tailProb_nonneg k u).symm
  have hmeas_inf : ∀ (T : Finset (Fin pos.1)) (hne : T.Nonempty),
      Measurable (fun x : (staticListPolicy hm0 ord).Ξ × (Fin n → ℝ≥0) =>
        T.inf' hne (fun k => (x.2 (emb k) : ℝ))) := fun T => by
    induction T using Finset.induction_on with
    | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
    | insert a s has ih =>
      intro hne
      by_cases hs : s.Nonempty
      · have h1 : Measurable (fun x : (staticListPolicy hm0 ord).Ξ × (Fin n → ℝ≥0) => (x.2 (emb a) : ℝ)) :=
          NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (emb a)).comp measurable_snd)
        have h2 := h1.min (ih hs)
        exact (by funext x; exact Finset.inf'_insert hs _ :
          (fun x : (staticListPolicy hm0 ord).Ξ × (Fin n → ℝ≥0) =>
            (insert a s).inf' hne (fun k => (x.2 (emb k) : ℝ))) =
          fun x => min (x.2 (emb a) : ℝ) (s.inf' hs (fun k => (x.2 (emb k) : ℝ)))) ▸ h2
      · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
        have h1 : Measurable (fun x : (staticListPolicy hm0 ord).Ξ × (Fin n → ℝ≥0) => (x.2 (emb a) : ℝ)) :=
          NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (emb a)).comp measurable_snd)
        exact (by funext x; exact Finset.inf'_singleton _ :
          (fun x : (staticListPolicy hm0 ord).Ξ × (Fin n → ℝ≥0) =>
            ({a} : Finset (Fin pos.1)).inf' hne (fun k => (x.2 (emb k) : ℝ))) =
          fun x => (x.2 (emb a) : ℝ)) ▸ h1
  have hterm2 : ∀ T ∈ (Finset.univ : Finset (Fin pos.1)).powersetCard m,
      ∀ hne : T.Nonempty,
        ∫⁻ x, ENNReal.ofReal (T.inf' hne (fun k => (x.2 (emb k) : ℝ)) - tstar_S) ∂μ_full =
          ∫⁻ u in Set.Ioi tstar_S, ENNReal.ofReal (∏ k ∈ T, I_S.tailProb k u) := by
    intro T _ hne
    let f : ((staticListPolicy hm0 ord).Ξ × (Fin n → ℝ≥0)) → ℝ≥0∞ :=
      fun x => ENNReal.ofReal (T.inf' hne (fun k => (x.2 (emb k) : ℝ)) - tstar_S)
    have hfm : Measurable f :=
      ENNReal.continuous_ofReal.measurable.comp ((hmeas_inf T hne).sub measurable_const)
    rw [lintegral_eq_lintegral_ofReal_lt μ_full hfm]
    -- Shift variable v = u + tstar_S!
    have hmeas_eq : ∀ u : ℝ, 0 < u →
        μ_full {x | ENNReal.ofReal u < f x} = ENNReal.ofReal (∏ k ∈ T, I_S.tailProb k (tstar_S + u)) := by
      intro u hu
      have hset : {x : (staticListPolicy hm0 ord).Ξ × (Fin n → ℝ≥0) | ENNReal.ofReal u < f x} =
          Set.univ ×ˢ Set.univ.pi (fun j : Fin n =>
            if ∃ k ∈ T, emb k = j then {p : ℝ≥0 | tstar_S + u < (p : ℝ)} else Set.univ) := by
        ext ⟨ξ, p⟩
        simp only [f, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_pi]
        constructor
        · intro hlt j; split_ifs with hex
          · obtain ⟨k, hkT, rfl⟩ := hex
            have h1 : u < T.inf' hne (fun l => (p (emb l) : ℝ)) - tstar_S :=
              (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.le).mp hlt
            have h2 := Finset.inf'_le (f := fun l => (p (emb l) : ℝ)) hkT
            intro _; change tstar_S + u < (p (emb k) : ℝ); linarith
          · intro _; exact trivial
        · intro hall
          refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.le).mpr ?_
          have : tstar_S + u < T.inf' hne (fun k => (p (emb k) : ℝ)) :=
            (Finset.lt_inf'_iff hne).mpr fun k hkT => by
              have h := hall (emb k) trivial
              rw [if_pos ⟨k, hkT, rfl⟩] at h; exact h
          linarith
      rw [hset]
      haveI : ∀ j : Fin n, IsProbabilityMeasure (I.law j) := I.prob
      change ((Measure.dirac ()).prod (Measure.pi I.law))
        (Set.univ ×ˢ Set.univ.pi (fun j : Fin n =>
          if ∃ k ∈ T, emb k = j then {p : ℝ≥0 | tstar_S + u < (p : ℝ)} else Set.univ)) = _
      rw [Measure.prod_prod, measure_univ, one_mul, Measure.pi_pi]
      let Simg : Finset (Fin n) := T.image emb
      rw [← Finset.prod_subset (Finset.subset_univ Simg)]
      · rw [Finset.prod_image fun _ _ _ _ h => emb.injective h,
          ENNReal.ofReal_prod_of_nonneg fun k _ => I_S.tailProb_nonneg k (tstar_S + u)]
        refine Finset.prod_congr rfl fun k hkT => ?_
        rw [if_pos ⟨k, hkT, rfl⟩]
        exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      · intro j _ hj
        have hno : ¬ ∃ k ∈ T, emb k = j := fun ⟨k, hkT, he⟩ =>
          hj (Finset.mem_image.mpr ⟨k, hkT, he⟩)
        rw [if_neg hno]; exact measure_univ
    calc ∫⁻ u in Set.Ioi (0 : ℝ), μ_full {x | ENNReal.ofReal u < f x}
        = ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (∏ k ∈ T, I_S.tailProb k (tstar_S + u)) :=
          setLIntegral_congr_fun measurableSet_Ioi hmeas_eq
      _ = ∫⁻ v in Set.Ioi tstar_S, ENNReal.ofReal (∏ k ∈ T, I_S.tailProb k v) := by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
          have hfn : ((Set.Ioi (0 : ℝ)).indicator fun u : ℝ => ENNReal.ofReal (∏ k ∈ T, I_S.tailProb k (tstar_S + u))) =
              fun u : ℝ => (Set.Ioi tstar_S).indicator (fun v : ℝ => ENNReal.ofReal (∏ k ∈ T, I_S.tailProb k v)) (tstar_S + u) := by
            funext u
            by_cases hu : 0 < u
            · have hlt : tstar_S < tstar_S + u := by linarith
              simp [Set.indicator_of_mem (show u ∈ Set.Ioi 0 from hu),
                Set.indicator_of_mem (show tstar_S + u ∈ Set.Ioi tstar_S from hlt)]
            · have hnlt : ¬ tstar_S < tstar_S + u := by linarith
              simp [Set.indicator_of_notMem (show u ∉ Set.Ioi 0 from hu),
                Set.indicator_of_notMem (show tstar_S + u ∉ Set.Ioi tstar_S from hnlt)]
          rw [hfn]
          exact MeasureTheory.lintegral_add_left_eq_self
            ((Set.Ioi tstar_S).indicator fun v : ℝ => ENNReal.ofReal (∏ k ∈ T, I_S.tailProb k v)) tstar_S
  -- Assemble the expectation bound!
  set O := (OPT m n hm0 I.eqRatio).toReal
  set O_S := (OPT m pos.1 hm0 I_S.eqRatio).toReal
  have hOS_le_O : O_S ≤ O :=
    ENNReal.toReal_mono (OPT_lt_top hm0 I.eqRatio).ne (OPT_sub_le hm0 I.eqRatio emb)
  have hOS0 : 0 ≤ O_S := ENNReal.toReal_nonneg
  have hO0 : 0 ≤ O := ENNReal.toReal_nonneg
  have hG_S : ∫ u in (0 : ℝ)..tstar_S, I_S.Q u ≤ Real.sqrt (O_S / cW m) :=
    wrk_for_exponent hm I_S ht0 (fun u hu0 hult => one_lt_Q_of_lt_tstar I_S hu0 hult)
      (Q_integrableOn I_S) (fun k => lintegral_trunc_eq_tailProb I_S k ht0)
  have hI1 : ∫⁻ u in Set.Ioc (0 : ℝ) tstar_S, ENNReal.ofReal (I_S.Q u) ≤
      ENNReal.ofReal (Real.sqrt (O_S / cW m)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((Q_integrableOn I_S).mono_set Ioc_subset_Ioi_self)
      (Filter.Eventually.of_forall I_S.Q_nonneg), ← intervalIntegral.integral_of_le ht0]
    exact ENNReal.ofReal_le_ofReal hG_S
  have hI2_raw : ∑ T ∈ ((Finset.univ : Finset (Fin pos.1)).powersetCard m).attach,
      ∫⁻ u in Set.Ioi tstar_S, ENNReal.ofReal (∏ k ∈ T.1, I_S.tailProb k u) ≤
      ENNReal.ofReal (1 / (m.factorial : ℝ)) * ∫⁻ u in Set.Ioi tstar_S, ENNReal.ofReal ((I_S.Q u) ^ m) := by
    rw [← lintegral_finset_sum_enn ((Finset.univ : Finset (Fin pos.1)).powersetCard m).attach
      (f := fun T u => ENNReal.ofReal (∏ k ∈ T.1, I_S.tailProb k u))
      fun T _ => ENNReal.measurable_ofReal.comp (Finset.measurable_prod T.1 fun k _ => (I_S.tailProb_antitone k).measurable),
      ← lintegral_const_mul _ (f := fun u => ENNReal.ofReal ((I_S.Q u) ^ m))
        (ENNReal.measurable_ofReal.comp (I_S.Q_antitone.measurable.pow_const m))]
    refine setLIntegral_mono' measurableSet_Ioi fun u _ => ?_
    rw [Finset.sum_attach (f := fun T => ENNReal.ofReal (∏ k ∈ T, I_S.tailProb k u)),
      ← ENNReal.ofReal_sum_of_nonneg fun T _ =>
        Finset.prod_nonneg fun k _ => I_S.tailProb_nonneg k u,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have he := elem_symm_le_pow_div_factorial (Finset.univ : Finset (Fin pos.1))
      (fun k => I_S.tailProb k u) (fun k _ => I_S.tailProb_nonneg k u) m
    simpa [Instance.Q, one_div, mul_comm, div_eq_mul_inv] using he
  have hI2_env : ∫⁻ u in Set.Ioi tstar_S, ENNReal.ofReal ((I_S.Q u) ^ m) ≤
      ENNReal.ofReal ((2 * (m : ℝ) / ((m : ℝ) - 1)) * Real.sqrt (O_S / cH m)) :=
    blk_envelope_integral hm ht0 hOS0 I_S.Q_nonneg I_S.Q_antitone
      (fun u hu => Q_le_one_of_tstar_le I_S hu)
      (fun u hu => hsb_OPT_bound hm I_S hu)
  have htot : ∫⁻ x, (staticListPolicy hm0 ord).startTime hm0 x j ∂μ_full ≤
      ENNReal.ofReal (CB m * Real.sqrt O) := by
    have hbound_int : ∫⁻ x, (staticListPolicy hm0 ord).startTime hm0 x j ∂μ_full ≤
        ENNReal.ofReal (Real.sqrt (O_S / cW m)) +
        ENNReal.ofReal (1 / (m.factorial : ℝ)) *
          ENNReal.ofReal ((2 * (m : ℝ) / ((m : ℝ) - 1)) * Real.sqrt (O_S / cH m)) := by
      calc ∫⁻ x, (staticListPolicy hm0 ord).startTime hm0 x j ∂μ_full
          ≤ ∫⁻ x, ((∑ k : Fin pos.1, min (x.2 (emb k) : ℝ≥0∞) (ENNReal.ofReal tstar_S)) +
              ∑ T ∈ ((Finset.univ : Finset (Fin pos.1)).powersetCard m).attach,
                ENNReal.ofReal (T.1.inf' (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp T.2).2]; omega))
                  (fun k => (x.2 (emb k) : ℝ)) - tstar_S)) ∂μ_full :=
            lintegral_mono fun x => by
              have hp := hpath x.2; exact hp
        _ = (∫⁻ x, (∑ k : Fin pos.1, min (x.2 (emb k) : ℝ≥0∞) (ENNReal.ofReal tstar_S)) ∂μ_full) +
            ∑ T ∈ ((Finset.univ : Finset (Fin pos.1)).powersetCard m).attach,
              ∫⁻ x, ENNReal.ofReal (T.1.inf' (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp T.2).2]; omega))
                (fun k => (x.2 (emb k) : ℝ)) - tstar_S) ∂μ_full := by
            rw [lintegral_add_left (by
              exact Finset.measurable_sum _ fun k _ =>
                (ENNReal.continuous_coe.measurable.comp ((measurable_pi_apply (emb k)).comp measurable_snd)).min measurable_const)]
            congr 1
            exact lintegral_finset_sum_enn ((Finset.univ : Finset (Fin pos.1)).powersetCard m).attach fun T _ => by
              have hne : T.1.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp T.2).2]; omega)
              exact ENNReal.continuous_ofReal.measurable.comp ((hmeas_inf T.1 hne).sub measurable_const)
        _ = (∫⁻ u in Set.Ioc (0 : ℝ) tstar_S, ENNReal.ofReal (I_S.Q u)) +
            ∑ T ∈ ((Finset.univ : Finset (Fin pos.1)).powersetCard m).attach,
              ∫⁻ u in Set.Ioi tstar_S, ENNReal.ofReal (∏ k ∈ T.1, I_S.tailProb k u) := by
            rw [hterm1]; congr 1
            exact Finset.sum_congr rfl fun T _ => hterm2 T.1 T.2 _
        _ ≤ _ := add_le_add hI1 (le_trans hI2_raw (mul_le_mul_of_nonneg_left hI2_env zero_le))
    refine le_trans hbound_int ?_
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hcH_pos : 0 < cH m := cH_pos hm0
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsqW : Real.sqrt (O_S / cW m) ≤ Real.sqrt O / Real.sqrt (cW m) := by
      rw [Real.sqrt_div hOS0]; exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hOS_le_O) (Real.sqrt_nonneg _)
    have hsqH : Real.sqrt (O_S / cH m) ≤ Real.sqrt O / Real.sqrt (cH m) := by
      rw [Real.sqrt_div hOS0]; exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hOS_le_O) (Real.sqrt_nonneg _)
    unfold CB
    have hfac_nn : 0 ≤ 1 / (m.factorial : ℝ) := by positivity
    have h1 : Real.sqrt (O_S / cW m) ≤ (1 + 1 / (m.factorial : ℝ)) / Real.sqrt (cW m) * Real.sqrt O := by
      calc Real.sqrt (O_S / cW m) ≤ Real.sqrt O / Real.sqrt (cW m) := hsqW
        _ = (1 / Real.sqrt (cW m)) * Real.sqrt O := by ring
        _ ≤ ((1 + 1 / (m.factorial : ℝ)) / Real.sqrt (cW m)) * Real.sqrt O :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)
    have h2 : (1 / (m.factorial : ℝ)) * ((2 * (m : ℝ) / ((m : ℝ) - 1)) * Real.sqrt (O_S / cH m)) ≤
        (4 * (m : ℝ) / (((m : ℝ) - 1) * (m.factorial : ℝ))) / Real.sqrt (cH m) * Real.sqrt O := by
      calc (1 / (m.factorial : ℝ)) * ((2 * (m : ℝ) / ((m : ℝ) - 1)) * Real.sqrt (O_S / cH m))
          ≤ (1 / (m.factorial : ℝ)) * ((2 * (m : ℝ) / ((m : ℝ) - 1)) * (Real.sqrt O / Real.sqrt (cH m))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqH (by positivity)) hfac_nn
        _ = (2 * (m : ℝ) / (((m : ℝ) - 1) * (m.factorial : ℝ))) / Real.sqrt (cH m) * Real.sqrt O := by
            field_simp
        _ ≤ (4 * (m : ℝ) / (((m : ℝ) - 1) * (m.factorial : ℝ))) / Real.sqrt (cH m) * Real.sqrt O :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith) (by positivity))
              (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    linarith
  calc (∫⁻ x, (staticListPolicy hm0 ord).startTime hm0 x j ∂μ_full).toReal
      ≤ (ENNReal.ofReal (CB m * Real.sqrt O)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
    _ = CB m * Real.sqrt O := ENNReal.toReal_ofReal (mul_nonneg (CB_nonneg hm) (Real.sqrt_nonneg _))

end BLK

end WseptFixedMachines
