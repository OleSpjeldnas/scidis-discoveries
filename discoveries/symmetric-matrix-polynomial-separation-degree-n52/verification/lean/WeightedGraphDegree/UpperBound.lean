import WeightedGraphDegree.Defs

open scoped BigOperators
open MvPolynomial

namespace WeightedGraphDegree

/-- Sum of natural subtractions equals subtraction of sums when pointwise `g i ≤ f i`. -/
private lemma sum_tsub_eq_tsub_sum {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, g i ≤ f i) :
    ∑ i ∈ s, (f i - g i) = (∑ i ∈ s, f i) - ∑ i ∈ s, g i := by
  have hle : ∑ i ∈ s, g i ≤ ∑ i ∈ s, f i := Finset.sum_le_sum h
  have hadd : ∑ i ∈ s, (f i - g i) + ∑ i ∈ s, g i = ∑ i ∈ s, f i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i hi => Nat.sub_add_cancel (h i hi))
  omega

/-- Large-filter step: when `r > 4n`, there is a fibre `T` with `2 * si T i ≤ si S i`
    such that for every nonempty `E ⊆ T` constant on row `i`,
    `m * r ≤ 4 * si S i * (phi R - phi E)`. -/
lemma large_filter_step {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    (h₀ : IsSymm A₀) (h₁ : IsSymm A₁)
    {R S : Finset (State n)} (hSR : S ⊆ R) (hS : S.Nonempty)
    {i j : Fin n}
    (hmin : ∀ h : Fin n, IsActive A₀ A₁ R h → si R i ≤ si R h)
    (hr_hi : 4 * n < (Vij A₀ A₁ S i j).card) :
    let r := (Vij A₀ A₁ S i j).card
    ∃ T F,
      T ⊆ S ∧ T.Nonempty ∧ T.card < S.card ∧
      Isolates A₀ A₁ S T F ∧
      F.totalDegree ≤ r - 1 ∧
      2 * si T i ≤ si S i ∧
      ∀ E : Finset (State n), E ⊆ T → E.Nonempty → RowConst A₀ A₁ E i →
        si R i * r ≤ 4 * si S i * (phi R - phi E) := by
  classical
  set V := Vij A₀ A₁ S i j with hV_def
  set r := V.card with hr_def
  set U := Ui S i with hU_def
  set t := si S i with ht_def
  have ht_pos : 0 < t := si_pos_of_nonempty hS i
  set D : Finset ((Bool × Fin n) × Fin n) := U ×ˢ Finset.univ with hD_def
  let f : (Bool × Fin n) × Fin n → ℝ := fun d => (if d.1.1 then A₁ else A₀) (d.1.2, d.2)
  let c : ℝ → ℕ := fun y => (D.filter (fun d => f d = y)).card
  set C := V.filter (fun x => 2 * c x ≤ t) with hC_def
  set H := V.filter (fun x => ¬ (2 * c x ≤ t)) with hH_def
  have hpart : C.card + H.card = r := by
    have := Finset.card_filter_add_card_filter_not (s := V) (p := fun x => 2 * c x ≤ t)
    simpa [hC_def, hH_def, hr_def] using this
  have hsum_c : ∑ x ∈ V, c x ≤ t * n := by
    have hdisj : Set.PairwiseDisjoint (V : Set ℝ) (fun x => D.filter (fun d => f d = x)) := by
      intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro d hx hy
      exact hxy ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    have hsub : V.biUnion (fun x => D.filter (fun d => f d = x)) ⊆ D := by
      intro d hd
      rcases Finset.mem_biUnion.mp hd with ⟨x, _, hx⟩
      exact (Finset.mem_filter.mp hx).1
    calc ∑ x ∈ V, c x
        = (V.biUnion (fun x => D.filter (fun d => f d = x))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ D.card := Finset.card_le_card hsub
      _ = t * n := by simp [hD_def, hU_def, ht_def, si]
  have hH_le : H.card ≤ 2 * n := by
    have h1 : H.card * t ≤ 2 * (t * n) := by
      calc H.card * t = ∑ _x ∈ H, t := by simp
        _ ≤ ∑ x ∈ H, 2 * c x := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            have := (Finset.mem_filter.mp hx).2
            omega
        _ = 2 * ∑ x ∈ H, c x := by rw [← Finset.mul_sum]
        _ ≤ 2 * ∑ x ∈ V, c x :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        _ ≤ 2 * (t * n) := Nat.mul_le_mul_left 2 hsum_c
    have h2 : H.card * t ≤ (2 * n) * t := by linarith
    exact Nat.le_of_mul_le_mul_right h2 ht_pos
  have hr_lt_2C : r < 2 * C.card := by omega
  -- Define J(u), d(u), bad, and W
  let J : Bool × Fin n → Finset (Fin n) := fun u => Finset.univ.filter (fun v => f (u, v) ∈ C)
  let d : Bool × Fin n → ℕ := fun u => (J u).card
  set bad := U.filter (fun u => 2 * t * d u < r) with hbad_def
  set W := bad.biUnion (fun u => (J u).image (fun v => f (u, v))) with hW_def
  have hW_sub_C : W ⊆ C := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨u, _, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.mp hv).2
  have hW_lt_C : W.card < C.card := by
    have h2tW : 2 * t * W.card < 2 * t * C.card := by
      have h1 : W.card ≤ ∑ u ∈ bad, d u := by
        calc W.card ≤ ∑ u ∈ bad, ((J u).image (fun v => f (u, v))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ u ∈ bad, (J u).card :=
              Finset.sum_le_sum (fun u _ => Finset.card_image_le)
      calc 2 * t * W.card
          ≤ 2 * t * ∑ u ∈ bad, d u := Nat.mul_le_mul_left _ h1
        _ = ∑ u ∈ bad, 2 * t * d u := by rw [Finset.mul_sum]
        _ ≤ ∑ _u ∈ bad, r := Finset.sum_le_sum (fun u hu => by
              have := (Finset.mem_filter.mp hu).2
              omega)
        _ = bad.card * r := by simp
        _ ≤ t * r := Nat.mul_le_mul_right r (Finset.card_le_card (Finset.filter_subset _ _))
        _ < t * (2 * C.card) := Nat.mul_lt_mul_of_pos_left hr_lt_2C ht_pos
        _ = 2 * t * C.card := by ring
    exact Nat.lt_of_mul_lt_mul_left h2tW
  have hdiff_ne : (C \ W).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hCW : C ⊆ W := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hCW
    omega
  obtain ⟨x, hxCW⟩ := hdiff_ne
  obtain ⟨hxC, hxW⟩ := Finset.mem_sdiff.mp hxCW
  obtain ⟨hxV, hcx⟩ := Finset.mem_filter.mp hxC
  set T := fibre A₀ A₁ S i j x with hT_def
  have hTS : T ⊆ S := fibre_subset S i j x
  have hTne : T.Nonempty := fibre_nonempty hxV
  have hTlt : T.card < S.card := fibre_card_lt (by
    have hn_pos : 0 < n := Nat.zero_lt_of_lt i.isLt
    have h1 : 2 ≤ r := by omega
    simpa [hr_def, hV_def] using h1)
  -- 2 * si T i ≤ t
  have h2t' : 2 * si T i ≤ t := by
    have hsub : Ui T i ⊆ (D.filter (fun p => f p = x)).image Prod.fst := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨s, hs, rfl⟩
      rcases mem_fibre.mp hs with ⟨hsS, hval⟩
      refine Finset.mem_image.mpr ⟨((s.1, s.2 i), s.2 j), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨s, hsS, rfl⟩
      · simpa [f, matY, act] using hval
    have hle : si T i ≤ c x := (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  refine ⟨T, filterPoly V i j x, hTS, hTne, hTlt,
    isolates_filterPoly S i j,
    totalDegree_filterPoly_le i j hxV,
    h2t', ?_⟩
  -- Round-end bound for any nonempty E ⊆ T with row i constant
  intro E hET hEne hEconst
  obtain ⟨s, hsE⟩ := hEne
  have hsT : s ∈ T := hET hsE
  obtain ⟨hsS, hsval⟩ := mem_fibre.mp hsT
  let u : Bool × Fin n := (s.1, s.2 i)
  have huU : u ∈ U := Finset.mem_image.mpr ⟨s, hsS, rfl⟩
  have hu_not_bad : u ∉ bad := by
    intro hbad
    apply hxW
    refine Finset.mem_biUnion.mpr ⟨u, hbad, Finset.mem_image.mpr ⟨s.2 j, ?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hfu : f (u, s.2 j) = x := by cases s.1 <;> simpa [f, u, matY, act] using hsval
      rw [hfu]
      exact Finset.mem_filter.mpr ⟨hxV, hcx⟩
    · cases s.1 <;> simpa [f, u, matY, act] using hsval
  have hdu : r ≤ 2 * t * d u := by
    have : ¬ (2 * t * d u < r) := fun hlt => hu_not_bad (Finset.mem_filter.mpr ⟨huU, hlt⟩)
    omega
  let K : Finset (Fin n) := Finset.univ.filter (fun h => matY A₀ A₁ s (i, h) ∈ C)
  have hK_card : K.card = d u := by
    have himg : K.image (fun h => s.2 h) = J u := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, K, J]
      constructor
      · rintro ⟨h, hhC, rfl⟩
        have hfh : f (u, s.2 h) = matY A₀ A₁ s (i, h) := by cases s.1 <;> simp [f, u, matY, act]
        rwa [hfh]
      · intro hvC
        refine ⟨s.2.symm v, ?_, by simp⟩
        have hfh : f (u, s.2 (s.2.symm v)) = matY A₀ A₁ s (i, s.2.symm v) := by
          cases s.1 <;> simp [f, u, matY, act]
        rw [← hfh]
        simpa using hvC
    change K.card = (J u).card
    rw [← himg, Finset.card_image_of_injective _ s.2.injective]
  have hm_ge_t : t ≤ si R i := si_mono hSR i
  have hstep : ∀ h ∈ K, si R i ≤ 2 * (si R h - si E h) := by
    intro h hhK
    set y := matY A₀ A₁ s (i, h) with hy_def
    have hyC : y ∈ C := (Finset.mem_filter.mp hhK).2
    have hcy : 2 * c y ≤ t := (Finset.mem_filter.mp hyC).2
    -- 1. Coordinate (i, h) varies on S, hence h is active on R, so si R i ≤ si R h
    have hvarS : 2 ≤ (Vij A₀ A₁ S i h).card := by
      by_contra hlt
      have hle1 : (Vij A₀ A₁ S i h).card ≤ 1 := by omega
      have hsubU : U ⊆ (D.filter (fun p => f p = y)).image Prod.fst := by
        intro u' hu'
        rcases Finset.mem_image.mp hu' with ⟨s', hs'S, rfl⟩
        have hs'y : matY A₀ A₁ s' (i, h) = y := by
          have hmem1 : matY A₀ A₁ s' (i, h) ∈ Vij A₀ A₁ S i h := mem_Vij.mpr ⟨s', hs'S, rfl⟩
          have hmem2 : y ∈ Vij A₀ A₁ S i h := mem_Vij.mpr ⟨s, hsS, rfl⟩
          exact Finset.card_le_one.mp hle1 _ hmem1 _ hmem2
        refine Finset.mem_image.mpr ⟨((s'.1, s'.2 i), s'.2 h), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu', Finset.mem_univ _⟩, ?_⟩
        simpa [f, matY, act] using hs'y
      have ht_le_cy : t ≤ c y := (Finset.card_le_card hsubU).trans Finset.card_image_le
      omega
    have hvarR : 2 ≤ (Vij A₀ A₁ R i h).card :=
      hvarS.trans (Finset.card_le_card (Vij_mono hSR i h))
    have hactR : IsActive A₀ A₁ R h := active_of_varying_right h₀ h₁ hvarR
    have hmh : si R i ≤ si R h := hmin h hactR
    -- 2. All states in E share value y at (i, h), so 2 * si E h ≤ t ≤ si R i
    have hsubEh : Ui E h ⊆ (D.filter (fun p => f p = y)).image (fun p => (p.1.1, p.2)) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨s', hs'E, rfl⟩
      have hs'S : s' ∈ S := hTS (hET hs'E)
      have hs'y : matY A₀ A₁ s' (i, h) = y := by
        have hmem1 : matY A₀ A₁ s' (i, h) ∈ Vij A₀ A₁ E i h := mem_Vij.mpr ⟨s', hs'E, rfl⟩
        have hmem2 : y ∈ Vij A₀ A₁ E i h := mem_Vij.mpr ⟨s, hsE, rfl⟩
        exact Finset.card_le_one.mp (hEconst h) _ hmem1 _ hmem2
      refine Finset.mem_image.mpr ⟨((s'.1, s'.2 i), s'.2 h), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨s', hs'S, rfl⟩
      · simpa [f, matY, act] using hs'y
    have hEh_le_cy : si E h ≤ c y := (Finset.card_le_card hsubEh).trans Finset.card_image_le
    omega
  have hmK : si R i * K.card ≤ 2 * (phi R - phi E) := by
    have hER : E ⊆ R := (hET.trans hTS).trans hSR
    calc si R i * K.card
        = ∑ _h ∈ K, si R i := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ h ∈ K, 2 * (si R h - si E h) := Finset.sum_le_sum hstep
      _ = 2 * ∑ h ∈ K, (si R h - si E h) := by rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ h : Fin n, (si R h - si E h) :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
      _ = 2 * (phi R - phi E) := by
          rw [sum_tsub_eq_tsub_sum Finset.univ (si R) (si E) (fun h _ => si_mono hER h)]
          rfl
  calc si R i * r
      ≤ si R i * (2 * t * d u) := Nat.mul_le_mul_left _ hdu
    _ = 2 * t * (si R i * K.card) := by rw [hK_card]; ring
    _ ≤ 2 * t * (2 * (phi R - phi E)) := Nat.mul_le_mul_left _ hmK
    _ = 4 * t * (phi R - phi E) := by ring

/-- Inner induction: starting from any nonempty `S ⊆ R`, isolate a nonempty `E ⊆ S`
    on which row `i` is constant, tracking small-filter cost `a` and large-filter cost `l`. -/
lemma inner_round {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    (h₀ : IsSymm A₀) (h₁ : IsSymm A₁)
    (R : Finset (State n)) (i : Fin n)
    (hmin : ∀ h : Fin n, IsActive A₀ A₁ R h → si R i ≤ si R h) :
    ∀ k : ℕ, ∀ S : Finset (State n), S.card ≤ k → S ⊆ R → S.Nonempty →
      ∃ E F a l,
        E ⊆ S ∧ E.Nonempty ∧ RowConst A₀ A₁ E i ∧
        Isolates A₀ A₁ S E F ∧
        F.totalDegree ≤ a + l ∧
        (2 * n) ^ a * E.card ^ (4 * n) ≤ S.card ^ (4 * n) ∧
        si R i * l ≤ 8 * si S i * (phi R - phi E) := by
  intro k
  induction k with
  | zero =>
    intro S hk _ hS
    have := Finset.card_pos.mpr hS
    omega
  | succ k ih =>
    intro S hk hSR hS
    by_cases hconst : RowConst A₀ A₁ S i
    · exact ⟨S, 1, 0, 0, Finset.Subset.rfl, hS, hconst, isolates_refl S, by simp, by simp, by simp⟩
    · have hact : IsActive A₀ A₁ S i := by
        rw [← not_isActive_iff_rowConst] at hconst
        exact not_not.mp hconst
      obtain ⟨j, hj⟩ := hact
      set r := (Vij A₀ A₁ S i j).card with hr_def
      by_cases hsmall : r ≤ 4 * n
      · obtain ⟨T, G, hTS, hTne, hTlt, hGiso, hGdeg, hGpow⟩ :=
          small_filter_step (A₀ := A₀) (A₁ := A₁) hj hsmall
        obtain ⟨E, H, a', l', hET, hEne, hEconst, hHiso, hHdeg, hHpow, hHl⟩ :=
          ih T (by omega) (hTS.trans hSR) hTne
        refine ⟨E, G * H, (r - 1) + a', l', hET.trans hTS, hEne, hEconst,
          isolates_mul hET hGiso hHiso, ?_, ?_, ?_⟩
        · calc (G * H).totalDegree
              ≤ G.totalDegree + H.totalDegree := totalDegree_mul G H
            _ ≤ (r - 1) + (a' + l') := Nat.add_le_add hGdeg hHdeg
            _ = (r - 1) + a' + l' := by ring
        · calc (2 * n) ^ ((r - 1) + a') * E.card ^ (4 * n)
              = (2 * n) ^ (r - 1) * ((2 * n) ^ a' * E.card ^ (4 * n)) := by
                rw [pow_add, mul_assoc]
            _ ≤ (2 * n) ^ (r - 1) * T.card ^ (4 * n) := Nat.mul_le_mul_left _ hHpow
            _ ≤ S.card ^ (4 * n) := hGpow
        · have hsiTS : si T i ≤ si S i := si_mono hTS i
          calc si R i * l'
              ≤ 8 * si T i * (phi R - phi E) := hHl
            _ ≤ 8 * si S i * (phi R - phi E) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hsiTS)
      · have hbig : 4 * n < r := by omega
        obtain ⟨T, G, hTS, hTne, hTlt, hGiso, hGdeg, h2t', hGr⟩ :=
          large_filter_step h₀ h₁ hSR hS hmin hbig
        obtain ⟨E, H, a', l', hET, hEne, hEconst, hHiso, hHdeg, hHpow, hHl⟩ :=
          ih T (by omega) (hTS.trans hSR) hTne
        refine ⟨E, G * H, a', (r - 1) + l', hET.trans hTS, hEne, hEconst,
          isolates_mul hET hGiso hHiso, ?_, ?_, ?_⟩
        · calc (G * H).totalDegree
              ≤ G.totalDegree + H.totalDegree := totalDegree_mul G H
            _ ≤ (r - 1) + (a' + l') := Nat.add_le_add hGdeg hHdeg
            _ = a' + ((r - 1) + l') := by ring
        · calc (2 * n) ^ a' * E.card ^ (4 * n)
              ≤ T.card ^ (4 * n) := hHpow
            _ ≤ S.card ^ (4 * n) := Nat.pow_le_pow_left (Finset.card_le_card hTS) _
        · have hcharge : si R i * (r - 1) ≤ 4 * si S i * (phi R - phi E) := by
            have := hGr E hET hEne hEconst
            exact (Nat.mul_le_mul_left _ (Nat.sub_le r 1)).trans this
          calc si R i * ((r - 1) + l')
              = si R i * (r - 1) + si R i * l' := by rw [mul_add]
            _ ≤ 4 * si S i * (phi R - phi E) + 8 * si T i * (phi R - phi E) :=
                Nat.add_le_add hcharge hHl
            _ = (4 * si S i + 4 * (2 * si T i)) * (phi R - phi E) := by ring
            _ ≤ (4 * si S i + 4 * si S i) * (phi R - phi E) :=
                Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h2t') _)
            _ = 8 * si S i * (phi R - phi E) := by ring

/-- Outer induction: starting from any nonempty `R`, isolate a nonempty `E ⊆ R`
    on which all coordinates are constant. -/
lemma outer_loop {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    (h₀ : IsSymm A₀) (h₁ : IsSymm A₁) :
    ∀ k : ℕ, ∀ R : Finset (State n), R.card ≤ k → R.Nonempty →
      ∃ E F a l,
        E ⊆ R ∧ E.Nonempty ∧
        (∀ i : Fin n, RowConst A₀ A₁ E i) ∧
        Isolates A₀ A₁ R E F ∧
        F.totalDegree ≤ a + l ∧
        (2 * n) ^ a * E.card ^ (4 * n) ≤ R.card ^ (4 * n) ∧
        l ≤ 8 * (phi R - phi E) := by
  intro k
  induction k with
  | zero =>
    intro R hk hR
    have := Finset.card_pos.mpr hR
    omega
  | succ k ih =>
    intro R hk hR
    by_cases hany : ∃ i : Fin n, IsActive A₀ A₁ R i
    · classical
      let actSet := Finset.univ.filter (fun i : Fin n => IsActive A₀ A₁ R i)
      have hactNe : actSet.Nonempty := by
        rcases hany with ⟨i, hi⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      obtain ⟨i, hiAct, himin⟩ := Finset.exists_min_image actSet (fun h => si R h) hactNe
      have hiR : IsActive A₀ A₁ R i := (Finset.mem_filter.mp hiAct).2
      have hmin : ∀ h : Fin n, IsActive A₀ A₁ R h → si R i ≤ si R h :=
        fun h hh => himin h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
      obtain ⟨T, G, a₁, l₁, hTR, hTne, hTconst, hGiso, hGdeg, hGpow, hGl⟩ :=
        inner_round h₀ h₁ R i hmin R.card R le_rfl Finset.Subset.rfl hR
      have hl₁ : l₁ ≤ 8 * (phi R - phi T) := by
        have hmpos : 0 < si R i := si_pos_of_nonempty hR i
        exact Nat.le_of_mul_le_mul_left (by simpa [mul_assoc, mul_left_comm, mul_comm] using hGl) hmpos
      have hTlt : T.card < R.card := by
        rcases hiR with ⟨j, hj⟩
        have hmem_var : ∃ s₁ ∈ R, ∃ s₂ ∈ R, matY A₀ A₁ s₁ (i, j) ≠ matY A₀ A₁ s₂ (i, j) := by
          obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (Vij A₀ A₁ R i j).card)
          rcases mem_Vij.mp hx with ⟨s₁, hs₁, rfl⟩
          rcases mem_Vij.mp hy with ⟨s₂, hs₂, rfl⟩
          exact ⟨s₁, hs₁, s₂, hs₂, hxy⟩
        rcases hmem_var with ⟨s₁, hs₁, s₂, hs₂, hneq⟩
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTR, ?_⟩)
        intro heq
        have hs₁T : s₁ ∈ T := heq ▸ hs₁
        have hs₂T : s₂ ∈ T := heq ▸ hs₂
        have hmem1 : matY A₀ A₁ s₁ (i, j) ∈ Vij A₀ A₁ T i j := mem_Vij.mpr ⟨s₁, hs₁T, rfl⟩
        have hmem2 : matY A₀ A₁ s₂ (i, j) ∈ Vij A₀ A₁ T i j := mem_Vij.mpr ⟨s₂, hs₂T, rfl⟩
        exact hneq (Finset.card_le_one.mp (hTconst j) _ hmem1 _ hmem2)
      obtain ⟨E, H, a₂, l₂, hET, hEne, hEconst, hHiso, hHdeg, hHpow, hHl⟩ :=
        ih T (by omega) hTne
      refine ⟨E, G * H, a₁ + a₂, l₁ + l₂, hET.trans hTR, hEne, hEconst,
        isolates_mul hET hGiso hHiso, ?_, ?_, ?_⟩
      · calc (G * H).totalDegree
            ≤ G.totalDegree + H.totalDegree := totalDegree_mul G H
          _ ≤ (a₁ + l₁) + (a₂ + l₂) := Nat.add_le_add hGdeg hHdeg
          _ = (a₁ + a₂) + (l₁ + l₂) := by ring
      · calc (2 * n) ^ (a₁ + a₂) * E.card ^ (4 * n)
            = (2 * n) ^ a₁ * ((2 * n) ^ a₂ * E.card ^ (4 * n)) := by
              rw [pow_add, mul_assoc]
          _ ≤ (2 * n) ^ a₁ * T.card ^ (4 * n) := Nat.mul_le_mul_left _ hHpow
          _ ≤ R.card ^ (4 * n) := hGpow
      · have hphi1 : phi E ≤ phi T := phi_mono hET
        have hphi2 : phi T ≤ phi R := phi_mono hTR
        omega
    · push Not at hany
      exact ⟨R, 1, 0, 0, Finset.Subset.rfl, hR,
        fun i => not_isActive_iff_rowConst.mp (hany i),
        isolates_refl R, by simp, by simp, by simp⟩

/-- Elementary factorial bound: `2 * n! ≤ (2 * n) ^ n` for `n ≥ 1`. -/
lemma two_mul_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    2 * n.factorial ≤ (2 * n) ^ n := by
  have hfact : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  calc 2 * n.factorial
      ≤ 2 ^ n * n ^ n := Nat.mul_le_mul h2 hfact
    _ = (2 * n) ^ n := by rw [mul_pow]

/-- Main upper bound: for every `n ≥ 3`, `Sep n (20 * n ^ 2)`. -/
theorem sep_upper (n : ℕ) (hn : 3 ≤ n) : Sep n (20 * n ^ 2) := by
  intro A₀ A₁ h₀ h₁ hnc
  have hΩne : (Finset.univ : Finset (State n)).Nonempty :=
    ⟨(false, 1), Finset.mem_univ _⟩
  obtain ⟨E, F, a, l, _, hEne, hEconst, hFiso, hFdeg, hFpow, hFl⟩ :=
    outer_loop h₀ h₁ (Finset.univ : Finset (State n)).card Finset.univ le_rfl hΩne
  -- Bound a ≤ 4 * n^2
  have ha_le : a ≤ 4 * n ^ 2 := by
    have hEcard : 1 ≤ E.card := Finset.card_pos.mpr hEne
    have hΩcard : (Finset.univ : Finset (State n)).card ≤ (2 * n) ^ n := by
      have : Fintype.card (State n) = 2 * n.factorial := by
        simp [State, Fintype.card_perm]
      simpa [this] using two_mul_factorial_le n (by omega)
    have hpow : (2 * n) ^ a ≤ (2 * n) ^ (4 * n ^ 2) := by
      calc (2 * n) ^ a
          = (2 * n) ^ a * 1 ^ (4 * n) := by simp
        _ ≤ (2 * n) ^ a * E.card ^ (4 * n) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hEcard _)
        _ ≤ (Finset.univ : Finset (State n)).card ^ (4 * n) := hFpow
        _ ≤ ((2 * n) ^ n) ^ (4 * n) := Nat.pow_le_pow_left hΩcard _
        _ = (2 * n) ^ (4 * n ^ 2) := by rw [← pow_mul]; congr 1; ring
    have hbase : 1 < 2 * n := by omega
    exact (Nat.pow_le_pow_iff_right hbase).mp hpow
  -- Bound l ≤ 16 * n^2
  have hl_le : l ≤ 16 * n ^ 2 := by
    have hphi_univ : phi (Finset.univ : Finset (State n)) ≤ 2 * n ^ 2 := phi_le _
    omega
  have hFdeg20 : F.totalDegree ≤ 20 * n ^ 2 := by omega
  -- All states in E share the same input bit b₀
  obtain ⟨s₀, hs₀E⟩ := hEne
  have hsame_bit : ∀ s ∈ E, s.1 = s₀.1 := by
    intro s hsE
    by_contra hdiff
    have hmat_eq : matY A₀ A₁ s = matY A₀ A₁ s₀ := by
      ext ⟨i, j⟩
      have h1 : matY A₀ A₁ s (i, j) ∈ Vij A₀ A₁ E i j := mem_Vij.mpr ⟨s, hsE, rfl⟩
      have h2 : matY A₀ A₁ s₀ (i, j) ∈ Vij A₀ A₁ E i j := mem_Vij.mpr ⟨s₀, hs₀E, rfl⟩
      exact Finset.card_le_one.mp (hEconst i j) _ h1 _ h2
    have hconj : ∃ σ : Equiv.Perm (Fin n), A₀ = act A₁ σ := by
      cases hs : s.1 <;> cases hs₀ : s₀.1
      · exfalso; exact hdiff (hs.trans hs₀.symm)
      · refine ⟨s₀.2 * s.2⁻¹, ?_⟩
        have h : act A₀ s.2 = act A₁ s₀.2 := by simpa [matY, hs, hs₀] using hmat_eq
        calc A₀ = act (act A₀ s.2) s.2⁻¹ := by rw [act_mul]; simp
          _ = act (act A₁ s₀.2) s.2⁻¹ := by rw [h]
          _ = act A₁ (s₀.2 * s.2⁻¹) := act_mul _ _ _
      · refine ⟨s.2 * s₀.2⁻¹, ?_⟩
        have h : act A₁ s.2 = act A₀ s₀.2 := by simpa [matY, hs, hs₀] using hmat_eq
        calc A₀ = act (act A₀ s₀.2) s₀.2⁻¹ := by rw [act_mul]; simp
          _ = act (act A₁ s.2) s₀.2⁻¹ := by rw [← h]
          _ = act A₁ (s.2 * s₀.2⁻¹) := act_mul _ _ _
      · exfalso; exact hdiff (hs.trans hs₀.symm)
    rcases hconj with ⟨σ, hσ⟩
    exact hnc σ hσ
  -- Invariantize F by summing over all π ∈ Perm (Fin n)
  let ren (π : Equiv.Perm (Fin n)) : MvPolynomial (Fin n × Fin n) ℝ :=
    rename (fun p : Fin n × Fin n => (π p.1, π p.2)) F
  let P : MvPolynomial (Fin n × Fin n) ℝ := ∑ π : Equiv.Perm (Fin n), ren π
  have heval_ren : ∀ (X : Fin n × Fin n → ℝ) (π : Equiv.Perm (Fin n)),
      eval X (ren π) = eval (act X π) F := by
    intro X π
    simp [ren, eval_rename, Function.comp_def]
    rfl
  have heval_P : ∀ X : Fin n × Fin n → ℝ,
      eval X P = ∑ π : Equiv.Perm (Fin n), eval (act X π) F := by
    intro X
    simp [P, map_sum, heval_ren]
  have hPinv : IsInvariant P := by
    intro X σ
    rw [heval_P, heval_P]
    simp_rw [act_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
  have hPdeg : P.totalDegree ≤ 20 * n ^ 2 := by
    have hsum_le : ∀ s : Finset (Equiv.Perm (Fin n)),
        (∑ π ∈ s, ren π).totalDegree ≤ s.sup (fun π => (ren π).totalDegree) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sup_insert]
        exact (totalDegree_add _ _).trans (max_le_max le_rfl ih)
    calc P.totalDegree
        ≤ Finset.univ.sup (fun π : Equiv.Perm (Fin n) => (ren π).totalDegree) :=
          hsum_le Finset.univ
      _ ≤ 20 * n ^ 2 := by
          refine Finset.sup_le (fun π _ => ?_)
          exact (MvPolynomial.totalDegree_rename_le _ _).trans hFdeg20
  have hPsep : eval A₀ P ≠ eval A₁ P := by
    have heval_bit : ∀ b : Bool,
        eval (if b then A₁ else A₀) P =
          ∑ π : Equiv.Perm (Fin n), if (b, π) ∈ E then (1 : ℝ) else 0 := by
      intro b
      rw [heval_P]
      refine Finset.sum_congr rfl (fun π _ => ?_)
      have h := hFiso (b, π) (Finset.mem_univ _)
      simpa [matY] using h
    have hpos : 0 < eval (if s₀.1 then A₁ else A₀) P := by
      rw [heval_bit s₀.1]
      have hterm : (if (s₀.1, s₀.2) ∈ E then (1 : ℝ) else 0) = 1 := by
        simp [hs₀E]
      calc (0 : ℝ) < if (s₀.1, s₀.2) ∈ E then (1 : ℝ) else 0 := by rw [hterm]; norm_num
        _ ≤ ∑ π : Equiv.Perm (Fin n), if (s₀.1, π) ∈ E then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun π : Equiv.Perm (Fin n) => if (s₀.1, π) ∈ E then (1 : ℝ) else 0)
              (fun π _ => by split_ifs <;> norm_num) (Finset.mem_univ s₀.2)
    have hzero : eval (if !s₀.1 then A₁ else A₀) P = 0 := by
      rw [heval_bit (!s₀.1)]
      refine Finset.sum_eq_zero (fun π _ => ?_)
      have hnot : (!s₀.1, π) ∉ E := by
        intro hmem
        have := hsame_bit (!s₀.1, π) hmem
        cases hs₀ : s₀.1 <;> simp [hs₀] at this
      simp [hnot]
    cases hs₀ : s₀.1
    · simp only [hs₀, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hpos hzero
      linarith
    · simp only [hs₀, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hpos hzero
      linarith
  exact ⟨P, hPinv, hPdeg, hPsep⟩

end WeightedGraphDegree
