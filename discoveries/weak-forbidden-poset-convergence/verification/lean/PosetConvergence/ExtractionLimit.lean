import PosetConvergence.ExtractionMain

open scoped BigOperators ENNReal

namespace PosetConvergence

/-! ## Section 1 (Part 3): Clopen Portmanteau, Face Consistency, Finite Drops, and (3) -/

/-! ### 1. Truncation to `extBox M` and Clopen Portmanteau -/

/-- Canonical embedding of a finite-integer configuration into `ExtSpace`. -/
def embedFin {ι κ : Type*} (x : FinSpace ι κ) : ExtSpace ι κ :=
  (fun i => (x.1 i : EInt), x.2)

/-- Truncate an extended integer `EInt := WithBot (WithTop ℤ)` to `eintBox M`. -/
def truncEInt (M : ℕ) (a : EInt) : EInt :=
  match a with
  | ⊥ => ⊥
  | (b : WithTop ℤ) =>
    match b with
    | ⊤ => ⊤
    | (k : ℤ) =>
      if k < -(M : ℤ) then ⊥
      else if (M : ℤ) < k then ⊤
      else (k : EInt)

lemma truncEInt_mem_eintBox (M : ℕ) (a : EInt) : truncEInt M a ∈ eintBox M := by
  cases a using WithBot.recBotCoe with
  | bot => simp [truncEInt, mem_eintBox_iff, eintInBox]
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top => simp [truncEInt, mem_eintBox_iff, eintInBox]
    | coe k =>
      dsimp only [truncEInt]
      split_ifs with h1 h2
      · simp [mem_eintBox_iff, eintInBox]
      · simp [mem_eintBox_iff, eintInBox]
      · rw [mem_eintBox_iff]
        change |k| ≤ (M : ℤ); rw [abs_le]; omega

lemma truncEInt_coe_eq_iff (M : ℕ) (ω₀ : EInt) (hω₀ : ω₀ ∈ eintBox M) (k : ℤ) :
    truncEInt M (k : EInt) = ω₀ ↔ eintMatch M ω₀ k := by
  cases ω₀ using WithBot.recBotCoe with
  | bot =>
    change (if k < -(M : ℤ) then (⊥ : EInt) else if (M : ℤ) < k then ⊤ else (k : EInt)) = ⊥ ↔
      k < -(M : ℤ)
    split_ifs with h1 h2
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · simp [h1]
    · simp [h1]
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top =>
      change (if k < -(M : ℤ) then (⊥ : EInt) else if (M : ℤ) < k then ⊤ else (k : EInt)) = ⊤ ↔
        (M : ℤ) < k
      split_ifs with h1 h2
      · constructor
        · intro h; simp at h
        · intro h; omega
      · exact ⟨fun _ => h2, fun _ => rfl⟩
      · constructor
        · intro h
          have : (k : WithTop ℤ) = ⊤ := WithBot.coe_injective h
          exact (WithTop.coe_ne_top this).elim
        · intro h; exact (h2 h).elim
    | coe z =>
      rw [mem_eintBox_iff] at hω₀
      change |z| ≤ (M : ℤ) at hω₀
      change (if k < -(M : ℤ) then (⊥ : EInt) else if (M : ℤ) < k then ⊤ else (k : EInt)) = (z : EInt) ↔
        k = z
      rw [abs_le] at hω₀
      split_ifs with h1 h2
      · constructor
        · intro h; exact (WithBot.bot_ne_coe h).elim
        · intro h; omega
      · constructor
        · intro h
          have : (⊤ : WithTop ℤ) = (z : WithTop ℤ) := WithBot.coe_injective h
          exact (WithTop.top_ne_coe this).elim
        · intro h; omega
      · constructor
        · intro h
          exact WithTop.coe_injective (WithBot.coe_injective h)
        · intro h; rw [h]

lemma truncEInt_idempotent (M : ℕ) (a : EInt) : truncEInt M (truncEInt M a) = truncEInt M a := by
  cases a using WithBot.recBotCoe with
  | bot => rfl
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top => rfl
    | coe k =>
      dsimp only [truncEInt]
      split_ifs with h1 h2
      · rfl
      · rfl
      · change (if k < -(M : ℤ) then (⊥ : EInt) else if (M : ℤ) < k then ⊤ else (k : EInt)) = (k : EInt)
        rw [ite_eq_right h1, ite_eq_right h2]

/-- Truncate a configuration in `ExtSpace ι κ` to `extBox M`. -/
def truncExt {ι κ : Type*} (M : ℕ) (ω : ExtSpace ι κ) : ExtSpace ι κ :=
  (fun i => truncEInt M (ω.1 i), ω.2)

lemma truncExt_idempotent {ι κ : Type*} (M : ℕ) (ω : ExtSpace ι κ) :
    truncExt M (truncExt M ω) = truncExt M ω :=
  Prod.ext (funext fun i => truncEInt_idempotent M (ω.1 i)) rfl

lemma truncExt_mem_extBox {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : ℕ) (ω : ExtSpace ι κ) :
    truncExt M ω ∈ extBox M := by
  rw [mem_extBox_iff]
  exact fun i => (mem_eintBox_iff M _).mp (truncEInt_mem_eintBox M (ω.1 i))

lemma truncExt_embedFin_eq_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : ℕ) (ω₀ : ExtSpace ι κ) (hω₀ : ω₀ ∈ extBox M)
    (x : FinSpace ι κ) :
    truncExt M (embedFin x) = ω₀ ↔ cylMatch M ω₀ x := by
  rw [mem_extBox_iff] at hω₀
  constructor
  · intro h
    refine ⟨fun i => (truncEInt_coe_eq_iff M (ω₀.1 i) ((mem_eintBox_iff M _).mpr (hω₀ i)) (x.1 i)).mp ?_,
      (congrArg Prod.snd h).symm⟩
    exact congrFun (congrArg Prod.fst h) i
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun i =>
      (truncEInt_coe_eq_iff M (ω₀.1 i) ((mem_eintBox_iff M _).mpr (hω₀ i)) (x.1 i)).mpr (h1 i)) h2.symm

lemma truncExt_comp_mono {ι κ : Type*} {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (ω : ExtSpace ι κ) :
    truncExt M₁ (truncExt M₂ ω) = truncExt M₁ ω := by
  refine Prod.ext (funext fun i => ?_) rfl
  dsimp only [truncExt]
  cases h : ω.1 i using WithBot.recBotCoe with
  | bot => rfl
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top => rfl
    | coe k =>
      dsimp only [truncEInt]
      by_cases h1 : k < -(M₂ : ℤ)
      · rw [ite_eq_left h1]
        change (⊥ : EInt) = if k < -(M₁ : ℤ) then ⊥ else if (M₁ : ℤ) < k then ⊤ else (k : EInt)
        rw [ite_eq_left (by omega : k < -(M₁ : ℤ))]
      · by_cases h2 : (M₂ : ℤ) < k
        · rw [ite_eq_right h1, ite_eq_left h2]
          change (⊤ : EInt) = if k < -(M₁ : ℤ) then ⊥ else if (M₁ : ℤ) < k then ⊤ else (k : EInt)
          rw [ite_eq_right (by omega : ¬ k < -(M₁ : ℤ)), ite_eq_left (by omega : (M₁ : ℤ) < k)]
        · rw [ite_eq_right h1, ite_eq_right h2]
          change (if k < -(M₁ : ℤ) then (⊥ : EInt) else if (M₁ : ℤ) < k then ⊤ else (k : EInt)) =
            (if k < -(M₁ : ℤ) then ⊥ else if (M₁ : ℤ) < k then ⊤ else (k : EInt))
          rfl

lemma truncExt_eq_of_cylMatch {ι κ : Type*} {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    {ω : ExtSpace ι κ} {x : FinSpace ι κ} (hm : cylMatch M₂ ω x) :
    truncExt M₁ (embedFin x) = truncExt M₁ ω := by
  refine Prod.ext (funext fun i => ?_) hm.2.symm
  dsimp only [truncExt, embedFin]
  have hmi := hm.1 i
  cases h : ω.1 i using WithBot.recBotCoe with
  | bot =>
    rw [h] at hmi; change x.1 i < -(M₂ : ℤ) at hmi
    change (if x.1 i < -(M₁ : ℤ) then (⊥ : EInt) else if (M₁ : ℤ) < x.1 i then ⊤ else (x.1 i : EInt)) = ⊥
    rw [ite_eq_left (by omega : x.1 i < -(M₁ : ℤ))]
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top =>
      rw [h] at hmi; change (M₂ : ℤ) < x.1 i at hmi
      change (if x.1 i < -(M₁ : ℤ) then (⊥ : EInt) else if (M₁ : ℤ) < x.1 i then ⊤ else (x.1 i : EInt)) = ⊤
      rw [ite_eq_right (by omega : ¬ x.1 i < -(M₁ : ℤ)), ite_eq_left (by omega : (M₁ : ℤ) < x.1 i)]
    | coe z =>
      rw [h] at hmi; change x.1 i = z at hmi
      rw [hmi]; rfl

/-- Exact Portmanteau identity on truncated boxes: for every `ω₀ ∈ extBox M`,
the limiting `ν`-mass of `{ω | truncExt M ω = ω₀}` equals `pCyl ω₀ M`. -/
theorem pmf_trunc_eq_pCyl {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (μ : ℕ → PMF (FinSpace ι κ)) (φ : ℕ → ℕ)
    (ν : PMF (ExtSpace ι κ)) (pCyl : ExtSpace ι κ → ℕ → ℝ)
    (hlim : ∀ ω M, Filter.Tendsto
      (fun k => ∑' x, if cylMatch M ω x then (μ (φ k) x).toReal else 0)
      Filter.atTop (nhds (pCyl ω M)))
    (hle : ∀ ω M, (ν ω).toReal ≤ pCyl ω M)
    (M : ℕ) (ω₀ : ExtSpace ι κ) (hω₀ : ω₀ ∈ extBox M) :
    ∑' ω, (if truncExt M ω = ω₀ then (ν ω).toReal else 0) = pCyl ω₀ M := by
  classical
  have hsum_box : ∀ M', ∑ ω ∈ extBox M', pCyl ω M' = 1 := by
    intro M'
    have hfin : ∀ n, ∑ ω ∈ extBox M', ∑' x, (if cylMatch M' ω x then (μ n x).toReal else 0) = 1 := by
      intro n
      have hsumm_x : Summable (fun x => (μ n x).toReal) :=
        ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
      rw [← Summable.tsum_finsetSum (fun ω _ =>
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hsumm_x)]
      have hpart : ∀ x : FinSpace ι κ,
          ∑ ω ∈ extBox M', (if cylMatch M' ω x then (μ n x).toReal else 0) = (μ n x).toReal := by
        intro x
        obtain ⟨ω₁, ⟨hω₁b, hω₁m⟩, hω₁u⟩ := exists_unique_cylMatch M' x
        rw [Finset.sum_eq_single ω₁]
        · simp [hω₁m]
        · intro ω hω hne
          have : ¬ cylMatch M' ω x := fun hm => hne (hω₁u ω ⟨hω, hm⟩)
          simp [this]
        · intro hn; exact (hn hω₁b).elim
      simp_rw [hpart]
      have := (ENNReal.tsum_toReal_eq (f := fun x => μ n x) (fun x => PMF.apply_ne_top _ x)).symm
      rw [PMF.tsum_coe, ENNReal.toReal_one] at this; exact this
    have ht := tendsto_finsetSum (extBox M') (fun ω _ => hlim ω M')
    rw [show (fun k => ∑ ω ∈ extBox M', ∑' x, if cylMatch M' ω x then (μ (φ k) x).toReal else 0) =
        fun _ => (1 : ℝ) from funext fun k => hfin (φ k)] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hle_each : ∀ ω₁ ∈ extBox M,
      ∑' ω, (if truncExt M ω = ω₁ then (ν ω).toReal else 0) ≤ pCyl ω₁ M := by
    intro ω₁ hω₁
    refine Real.tsum_le_of_sum_le (fun ω => by split_ifs <;> positivity) (fun S => ?_)
    let M' : ℕ := max M (S.sup (fun ω => Finset.univ.sup (fun i =>
      match ω.1 i with | ⊥ => 0 | ⊤ => 0 | (k : ℤ) => k.natAbs)))
    have hMM' : M ≤ M' := le_max_left _ _
    have hSsub : S ⊆ extBox M' := by
      intro ω hω; rw [mem_extBox_iff]; intro i
      cases h : ω.1 i using WithBot.recBotCoe with
      | bot => trivial
      | coe b =>
        cases b using WithTop.recTopCoe with
        | top => trivial
        | coe k =>
          change |k| ≤ (M' : ℤ)
          have h1 : k.natAbs ≤ Finset.univ.sup (fun j =>
              match ω.1 j with | ⊥ => 0 | ⊤ => 0 | (z : ℤ) => z.natAbs) := by
            have := Finset.le_sup (f := fun j =>
              match ω.1 j with | ⊥ => 0 | ⊤ => 0 | (z : ℤ) => z.natAbs) (Finset.mem_univ i)
            rw [h] at this; exact this
          have h2 := Finset.le_sup (f := fun ω' => Finset.univ.sup (fun j =>
              match ω'.1 j with | ⊥ => 0 | ⊤ => 0 | (z : ℤ) => z.natAbs)) hω
          have h3 : k.natAbs ≤ M' := (h1.trans h2).trans (le_max_right _ _)
          have : (k.natAbs : ℤ) = |k| := Int.natCast_natAbs k
          omega
    let S' := S.filter (fun ω => truncExt M ω = ω₁)
    have hsum_eq : ∑ ω ∈ S, (if truncExt M ω = ω₁ then (ν ω).toReal else 0) =
        ∑ ω ∈ S', (ν ω).toReal := by
      simp [S', Finset.sum_filter]
    rw [hsum_eq]
    have hstep1 : ∑ ω ∈ S', (ν ω).toReal ≤ ∑ ω ∈ S', pCyl ω M' :=
      Finset.sum_le_sum (fun ω _ => hle ω M')
    have hstep2 : ∑ ω ∈ S', pCyl ω M' ≤ pCyl ω₁ M := by
      refine le_of_tendsto_of_tendsto (tendsto_finsetSum S' (fun ω _ => hlim ω M')) (hlim ω₁ M)
        (Filter.Eventually.of_forall fun k => ?_)
      dsimp only
      have hsumm_x : Summable (fun x => (μ (φ k) x).toReal) :=
        ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
      rw [← Summable.tsum_finsetSum (fun ω _ =>
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hsumm_x)]
      refine Summable.tsum_le_tsum (fun x => ?_)
        (summable_sum (fun ω _ =>
          Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
            (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hsumm_x))
        (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hsumm_x)
      by_cases hex : ∃ ω ∈ S', cylMatch M' ω x
      · obtain ⟨ω₂, hω₂S, hω₂m⟩ := hex
        have hω₂b : ω₂ ∈ extBox M' := hSsub (Finset.mem_filter.mp hω₂S).1
        have hω₂t : truncExt M ω₂ = ω₁ := (Finset.mem_filter.mp hω₂S).2
        have hm₁ : cylMatch M ω₁ x := by
          rw [← truncExt_embedFin_eq_iff M ω₁ hω₁ x, truncExt_eq_of_cylMatch hMM' hω₂m, hω₂t]
        rw [Finset.sum_eq_single ω₂]
        · simp [hω₂m, hm₁]
        · intro ω hω hne
          have hnot : ¬ cylMatch M' ω x := fun hm =>
            hne ((exists_unique_cylMatch M' x).choose_spec.2 ω ⟨hSsub (Finset.mem_filter.mp hω).1, hm⟩ |>.trans
              ((exists_unique_cylMatch M' x).choose_spec.2 ω₂ ⟨hω₂b, hω₂m⟩).symm)
          simp [hnot]
        · intro hn; exact (hn hω₂S).elim
      · push Not at hex
        rw [Finset.sum_eq_zero (fun ω hω => by simp [hex ω hω])]
        split_ifs <;> positivity
    exact hstep1.trans hstep2
  -- Sum over all `ω₁ ∈ extBox M`: both sides equal `1`, so equality holds term by term!
  have hsumm_ν : Summable (fun ω => (ν ω).toReal) :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hsum_lhs : ∑ ω₁ ∈ extBox M, ∑' ω, (if truncExt M ω = ω₁ then (ν ω).toReal else 0) = 1 := by
    rw [← Summable.tsum_finsetSum (fun ω₁ _ =>
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hsumm_ν)]
    have hpart : ∀ ω : ExtSpace ι κ,
        ∑ ω₁ ∈ extBox M, (if truncExt M ω = ω₁ then (ν ω).toReal else 0) = (ν ω).toReal := by
      intro ω
      rw [Finset.sum_eq_single (truncExt M ω)]
      · simp
      · intro ω₁ _ hne; simp [Ne.symm hne]
      · intro hn; exact (hn (truncExt_mem_extBox M ω)).elim
    simp_rw [hpart]
    have := (ENNReal.tsum_toReal_eq (f := fun ω => ν ω) (fun ω => PMF.apply_ne_top _ ω)).symm
    rw [PMF.tsum_coe, ENNReal.toReal_one] at this; exact this
  by_contra hne
  have hlt : ∑' ω, (if truncExt M ω = ω₀ then (ν ω).toReal else 0) < pCyl ω₀ M :=
    lt_of_le_of_ne (hle_each ω₀ hω₀) hne
  have hstrict := Finset.sum_lt_sum hle_each ⟨ω₀, hω₀, hlt⟩
  linarith [hsum_lhs, hsum_box M]

/-- **Clopen Portmanteau for truncated functions**:
for any `g : ExtSpace ι κ → ℝ` that factors through `truncExt M`,
`E_{μ(φ k)}[g ∘ embedFin] → E_ν[g]`. -/
theorem tendsto_expect_of_trunc {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (μ : ℕ → PMF (FinSpace ι κ)) (φ : ℕ → ℕ)
    (ν : PMF (ExtSpace ι κ)) (pCyl : ExtSpace ι κ → ℕ → ℝ)
    (hlim : ∀ ω M, Filter.Tendsto
      (fun k => ∑' x, if cylMatch M ω x then (μ (φ k) x).toReal else 0)
      Filter.atTop (nhds (pCyl ω M)))
    (hle : ∀ ω M, (ν ω).toReal ≤ pCyl ω M)
    (M : ℕ) (g : ExtSpace ι κ → ℝ)
    (hg : ∀ ω, g (truncExt M ω) = g ω) :
    Filter.Tendsto (fun k => ∑' x, (μ (φ k) x).toReal * g (embedFin x))
      Filter.atTop (nhds (∑' ω, (ν ω).toReal * g ω)) := by
  classical
  have hsumm_ν : Summable (fun ω => (ν ω).toReal) :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  let B : ℝ := (extBox M).sup' (⟨truncExt M (fun _ => ⊥, fun _ => false), truncExt_mem_extBox M _⟩)
    (fun ω₀ => |g ω₀|)
  have hg_bdd : ∀ ω, |g ω| ≤ B := fun ω => by
    rw [← hg ω]
    exact Finset.le_sup' (fun ω₀ => |g ω₀|) (truncExt_mem_extBox M ω)
  have hlim_eq : ∑' ω, (ν ω).toReal * g ω = ∑ ω₀ ∈ extBox M, pCyl ω₀ M * g ω₀ := by
    have hsplit : ∀ ω, (ν ω).toReal * g ω =
        ∑ ω₀ ∈ extBox M, (if truncExt M ω = ω₀ then (ν ω).toReal else 0) * g ω₀ := by
      intro ω
      rw [Finset.sum_eq_single (truncExt M ω)]
      · simp [hg ω]
      · intro ω₀ _ hne; simp [Ne.symm hne]
      · intro hn; exact (hn (truncExt_mem_extBox M ω)).elim
    simp_rw [hsplit]
    rw [Summable.tsum_finsetSum (fun ω₀ _ =>
      (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hsumm_ν).mul_right (g ω₀))]
    refine Finset.sum_congr rfl (fun ω₀ hω₀ => ?_)
    rw [tsum_mul_right, pmf_trunc_eq_pCyl μ φ ν pCyl hlim hle M ω₀ hω₀]
  have hfin_eq : ∀ k, ∑' x, (μ (φ k) x).toReal * g (embedFin x) =
      ∑ ω₀ ∈ extBox M, (∑' x, if cylMatch M ω₀ x then (μ (φ k) x).toReal else 0) * g ω₀ := by
    intro k
    have hsumm_x : Summable (fun x => (μ (φ k) x).toReal) :=
      ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
    have hsplit : ∀ x, (μ (φ k) x).toReal * g (embedFin x) =
        ∑ ω₀ ∈ extBox M, (if cylMatch M ω₀ x then (μ (φ k) x).toReal else 0) * g ω₀ := by
      intro x
      obtain ⟨ω₁, ⟨hω₁b, hω₁m⟩, hω₁u⟩ := exists_unique_cylMatch M x
      rw [Finset.sum_eq_single ω₁]
      · simp only [hω₁m, ↓reduceIte]
        rw [← (truncExt_embedFin_eq_iff M ω₁ hω₁b x).mpr hω₁m, hg]
      · intro ω₀ hω₀ hne
        have : ¬ cylMatch M ω₀ x := fun hm => hne (hω₁u ω₀ ⟨hω₀, hm⟩)
        simp [this]
      · intro hn; exact (hn hω₁b).elim
    simp_rw [hsplit]
    rw [Summable.tsum_finsetSum (fun ω₀ _ =>
      (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hsumm_x).mul_right (g ω₀))]
    refine Finset.sum_congr rfl (fun ω₀ _ => by rw [tsum_mul_right])
  simp_rw [hfin_eq, hlim_eq]
  exact tendsto_finsetSum (extBox M) (fun ω₀ _ => (hlim ω₀ M).mul_const (g ω₀))

/-- Special case of `tendsto_expect_of_trunc` for indicators of truncated events. -/
theorem tendsto_prob_of_trunc {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (μ : ℕ → PMF (FinSpace ι κ)) (φ : ℕ → ℕ)
    (ν : PMF (ExtSpace ι κ)) (pCyl : ExtSpace ι κ → ℕ → ℝ)
    (hlim : ∀ ω M, Filter.Tendsto
      (fun k => ∑' x, if cylMatch M ω x then (μ (φ k) x).toReal else 0)
      Filter.atTop (nhds (pCyl ω M)))
    (hle : ∀ ω M, (ν ω).toReal ≤ pCyl ω M)
    (M : ℕ) (E : ExtSpace ι κ → Prop) [DecidablePred E]
    (hE : ∀ ω, E (truncExt M ω) ↔ E ω) :
    Filter.Tendsto (fun k => ∑' x, if E (embedFin x) then (μ (φ k) x).toReal else 0)
      Filter.atTop (nhds (∑' ω, if E ω then (ν ω).toReal else 0)) := by
  have h := tendsto_expect_of_trunc μ φ ν pCyl hlim hle M
    (fun ω => if E ω then (1 : ℝ) else 0)
    (fun ω => by simp [hE ω])
  have h1 : (fun k => ∑' x, (μ (φ k) x).toReal * if E (embedFin x) then (1 : ℝ) else 0) =
      (fun k => ∑' x, if E (embedFin x) then (μ (φ k) x).toReal else 0) :=
    funext fun k => by congr 1; funext x; by_cases hx : E (embedFin x) <;> simp [hx]
  have h2 : ∑' ω, (ν ω).toReal * (if E ω then (1 : ℝ) else 0) =
      ∑' ω, if E ω then (ν ω).toReal else 0 := by
    congr 1; funext ω; by_cases hω : E ω <;> simp [hω]
  rwa [h1, h2] at h

/-- Support approximation: any positive-mass limiting configuration `ω`
is matched up to radius `M` by some finite-sample configuration in the support of `μ (φ k)`. -/
lemma exists_support_approx {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (μ : ℕ → PMF (FinSpace ι κ)) (φ : ℕ → ℕ)
    (ν : PMF (ExtSpace ι κ)) (pCyl : ExtSpace ι κ → ℕ → ℝ)
    (hlim : ∀ ω M, Filter.Tendsto
      (fun k => ∑' x, if cylMatch M ω x then (μ (φ k) x).toReal else 0)
      Filter.atTop (nhds (pCyl ω M)))
    (hle : ∀ ω M, (ν ω).toReal ≤ pCyl ω M)
    {ω : ExtSpace ι κ} (hpos : ν ω ≠ 0) (M : ℕ) :
    ∃ k : ℕ, ∃ x : FinSpace ι κ, μ (φ k) x ≠ 0 ∧ cylMatch M ω x := by
  have hp_pos : 0 < (ν ω).toReal := ENNReal.toReal_pos hpos (PMF.apply_ne_top ν ω)
  have hpc_pos : 0 < pCyl ω M := lt_of_lt_of_le hp_pos (hle ω M)
  obtain ⟨k, hk⟩ := ((hlim ω M).eventually (Ioi_mem_nhds hpc_pos)).exists
  by_contra hnone; push Not at hnone
  have h0 : ∑' x, (if cylMatch M ω x then (μ (φ k) x).toReal else 0) = 0 := by
    have hfn : (fun x => if cylMatch M ω x then (μ (φ k) x).toReal else 0) = fun _ => 0 :=
      funext fun x => by
        by_cases hm : cylMatch M ω x
        · rw [if_pos hm, show μ (φ k) x = 0 from by_contra fun hne => hnone k x hne hm, ENNReal.toReal_zero]
        · simp [hm]
    rw [hfn, tsum_zero]
  linarith

/-! ### 2. Finite-Sample Data Space and Uniform Sampling Laws -/

/-- Index type for all pairwise height differences in dimension `d`. -/
abbrev DataI (Ps : List FinPoset) (L d : ℕ) : Type :=
  (Label Ps L × Finset (Fin d)) × (Label Ps L × Finset (Fin d))

/-- Index type for all chain-label hit flags in dimension `d`. -/
abbrev DataK (L d : ℕ) : Type :=
  Fin L × Finset (Fin d)

/-- Finite-sample configuration extracted from permutation `π : Perm (Fin n)` in dimension `d`. -/
noncomputable def sampleData {Ps : List FinPoset} {L n d w : ℕ}
    (hd : d ≤ n) (hw : w + d ≤ n) (F : Finset (Finset (Fin n)))
    (π : Equiv.Perm (Fin n)) : FinSpace (DataI Ps L d) (DataK L d) :=
  letI := Classical.propDecidable
  (fun p => (occTime hd hw F π p.1.1 p.1.2 : ℤ) - (occTime hd hw F π p.2.1 p.2.2 : ℤ),
   fun p => decide (colSet hd π p.2 (occTime (Ps := Ps) hd hw F π (.chain p.1) p.2) ∈ F))

/-- Uniform `PMF` on `Equiv.Perm (Fin n)` (avoids `MeasurableSpace` requirement). -/
noncomputable def uniformPermPMF (n : ℕ) : PMF (Equiv.Perm (Fin n)) :=
  ⟨fun _ => ((n.factorial : ℕ) : ℝ≥0∞)⁻¹, by
    have hsum : ∑' _ : Equiv.Perm (Fin n), ((n.factorial : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.factorial_pos n).ne') (ENNReal.natCast_ne_top _)
    exact hsum ▸ CompleteLattice.summable.hasSum⟩

/-- Finite-sample law on `FinSpace (DataI Ps L d) (DataK L d)` induced by uniform `π : Perm (Fin n)`. -/
noncomputable def samplePMF {Ps : List FinPoset} {L n d w : ℕ}
    (hd : d ≤ n) (hw : w + d ≤ n) (F : Finset (Finset (Fin n))) :
    PMF (FinSpace (DataI Ps L d) (DataK L d)) :=
  (uniformPermPMF n).map (sampleData (Ps := Ps) (L := L) hd hw F)

lemma samplePMF_apply {Ps : List FinPoset} {L n d w : ℕ}
    (hd : d ≤ n) (hw : w + d ≤ n) (F : Finset (Finset (Fin n)))
    (x : FinSpace (DataI Ps L d) (DataK L d)) :
    (samplePMF (Ps := Ps) (L := L) hd hw F x).toReal =
    (∑ π : Equiv.Perm (Fin n), if sampleData (Ps := Ps) (L := L) hd hw F π = x then (1 : ℝ) else 0) /
    (n.factorial : ℝ) := by
  classical
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  unfold samplePMF
  rw [PMF.map_apply, tsum_fintype]
  have hsum_eq : (∑ b : Equiv.Perm (Fin n),
      if x = sampleData (Ps := Ps) (L := L) hd hw F b then uniformPermPMF n b else 0).toReal =
      (∑ π : Equiv.Perm (Fin n),
        (if sampleData (Ps := Ps) (L := L) hd hw F π = x then (1 : ℝ) else 0)) / (n.factorial : ℝ) := by
    rw [show (∑ b : Equiv.Perm (Fin n),
        if x = sampleData (Ps := Ps) (L := L) hd hw F b then uniformPermPMF n b else 0) =
        ∑ π : Equiv.Perm (Fin n),
          ENNReal.ofReal ((if sampleData (Ps := Ps) (L := L) hd hw F π = x then (1 : ℝ) else 0) / (n.factorial : ℝ)) from
      Finset.sum_congr rfl (fun π _ => by
        by_cases h : sampleData (Ps := Ps) (L := L) hd hw F π = x
        · rw [if_pos h.symm, if_pos h, one_div, ENNReal.ofReal_inv_of_pos hfac_pos, ENNReal.ofReal_natCast]; rfl
        · rw [if_neg (Ne.symm h), if_neg h, zero_div, ENNReal.ofReal_zero])]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split_ifs <;> positivity),
      ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)),
      ← Finset.sum_div]
  convert hsum_eq using 2
  congr 1; funext b; by_cases h : x = sampleData (Ps := Ps) (L := L) hd hw F b <;> simp [h]

lemma samplePMF_expect {Ps : List FinPoset} {L n d w : ℕ}
    (hd : d ≤ n) (hw : w + d ≤ n) (F : Finset (Finset (Fin n)))
    (g : FinSpace (DataI Ps L d) (DataK L d) → ℝ) :
    ∑' x, (samplePMF (Ps := Ps) (L := L) hd hw F x).toReal * g x =
    (∑ π : Equiv.Perm (Fin n), g (sampleData (Ps := Ps) (L := L) hd hw F π)) / (n.factorial : ℝ) := by
  classical
  have hne : ∀ x, samplePMF (Ps := Ps) (L := L) hd hw F x ≠ 0 → ∃ π, sampleData (Ps := Ps) (L := L) hd hw F π = x := by
    intro x hx
    unfold samplePMF at hx
    rw [PMF.map_apply, tsum_fintype] at hx
    by_contra hnone; push Not at hnone
    apply hx
    exact Finset.sum_eq_zero (fun π _ => by simp [Ne.symm (hnone π)])
  let img := Finset.univ.image (sampleData (Ps := Ps) (L := L) hd hw F)
  have htsum : ∑' x, (samplePMF (Ps := Ps) (L := L) hd hw F x).toReal * g x =
      ∑ x ∈ img, (samplePMF (Ps := Ps) (L := L) hd hw F x).toReal * g x := by
    refine tsum_eq_sum (fun x hx => ?_)
    have h0 : samplePMF (Ps := Ps) (L := L) hd hw F x = 0 := by
      by_contra hne0
      obtain ⟨π, rfl⟩ := hne x hne0
      exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    simp [h0]
  rw [htsum]
  simp_rw [samplePMF_apply, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  rw [Finset.sum_eq_single (sampleData (Ps := Ps) (L := L) hd hw F π)]
  · simp
  · intro x _ hne; simp [Ne.symm hne]
  · intro hn; exact (hn (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim

lemma samplePMF_mem_support {Ps : List FinPoset} {L n d w : ℕ}
    (hd : d ≤ n) (hw : w + d ≤ n) (F : Finset (Finset (Fin n)))
    {x : FinSpace (DataI Ps L d) (DataK L d)} (hx : samplePMF (Ps := Ps) (L := L) hd hw F x ≠ 0) :
    ∃ π : Equiv.Perm (Fin n), sampleData (Ps := Ps) (L := L) hd hw F π = x := by
  classical
  unfold samplePMF at hx
  rw [PMF.map_apply, tsum_fintype] at hx
  by_contra hnone; push Not at hnone
  apply hx
  exact Finset.sum_eq_zero (fun π _ => by simp [Ne.symm (hnone π)])

/-! ### 3. Property 1: Coordinate Permutation & Face Restriction Bijections -/

/-- Lift a permutation `σ : Perm (Fin d)` to `Perm (Fin n)` fixing indices `≥ d`. -/
def embedPerm {n d : ℕ} (hd : d ≤ n) (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin n) where
  toFun i := if h : i.val < d then ⟨(σ ⟨i.val, h⟩).val, lt_of_lt_of_le (σ ⟨i.val, h⟩).isLt hd⟩ else i
  invFun i := if h : i.val < d then ⟨(σ.symm ⟨i.val, h⟩).val, lt_of_lt_of_le (σ.symm ⟨i.val, h⟩).isLt hd⟩ else i
  left_inv i := by
    ext; by_cases h : i.val < d
    · have hlt : (σ ⟨i.val, h⟩).val < d := (σ ⟨i.val, h⟩).isLt
      simp only [h, hlt, ↓reduceDIte]
      change (σ.symm (σ ⟨i.val, h⟩)).val = i.val
      simp
    · simp [h]
  right_inv i := by
    ext; by_cases h : i.val < d
    · have hlt : (σ.symm ⟨i.val, h⟩).val < d := (σ.symm ⟨i.val, h⟩).isLt
      simp only [h, hlt, ↓reduceDIte]
      change (σ (σ.symm ⟨i.val, h⟩)).val = i.val
      simp
    · simp [h]

lemma colSet_embedPerm {n d : ℕ} (hd : d ≤ n) (σ : Equiv.Perm (Fin d))
    (π : Equiv.Perm (Fin n)) (x : Finset (Fin d)) (t : ℕ) :
    colSet hd (π * embedPerm hd σ) x t = colSet hd π (x.image σ) t := by
  ext y
  simp only [colSet, horizSet, vertSet, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
  apply or_congr
  · constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨σ i, ⟨i, hi, rfl⟩, ?_⟩
      congr 1; ext; dsimp only [embedPerm, Equiv.coe_fn_mk]
      rw [dite_eq_left i.isLt]
    · rintro ⟨a, ⟨i, hi, rfl⟩, rfl⟩
      refine ⟨i, hi, ?_⟩
      congr 1; ext; dsimp only [embedPerm, Equiv.coe_fn_mk]
      rw [dite_eq_left i.isLt]
  · constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, hi, ?_⟩
      congr 1; ext; dsimp only [embedPerm, Equiv.coe_fn_mk]
      rw [dite_eq_right (show ¬ i.val < d by omega)]
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, hi, ?_⟩
      congr 1; ext; dsimp only [embedPerm, Equiv.coe_fn_mk]
      rw [dite_eq_right (show ¬ i.val < d by omega)]

lemma occTime_embedPerm {Ps : List FinPoset} {L n d w : ℕ}
    (hd : d ≤ n) (hw : w + d ≤ n) (F : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin d)) (π : Equiv.Perm (Fin n))
    (Q : Label Ps L) (x : Finset (Fin d)) :
    occTime hd hw F (π * embedPerm hd σ) Q x = occTime hd hw F π Q (x.image σ) := by
  apply le_antisymm
  · rw [occTime_le_iff, colSet_embedPerm]; exact occTime_spec hd hw F π Q (x.image σ)
  · rw [occTime_le_iff, ← colSet_embedPerm]; exact occTime_spec hd hw F (π * embedPerm hd σ) Q x

/-- Lift a subset of `Fin d` into `Fin (d + 1)` without coordinate `d` (`bit = 0`). -/
def liftZero {d : ℕ} (x : Finset (Fin d)) : Finset (Fin (d + 1)) :=
  x.image Fin.castSucc

/-- Lift a subset of `Fin d` into `Fin (d + 1)` with coordinate `d` (`bit = 1`). -/
def liftOne {d : ℕ} (x : Finset (Fin d)) : Finset (Fin (d + 1)) :=
  insert (Fin.last d) (liftZero x)

/-- Forward map for `rotLast`. -/
def rotLastFun {n : ℕ} (d : ℕ) (hd : d < n) (i : Fin n) : Fin n :=
  if i.val < d then i
  else if h : i.val + 1 < n then ⟨i.val + 1, h⟩
  else ⟨d, hd⟩

/-- Inverse map for `rotLast`. -/
def rotLastInv {n : ℕ} (d : ℕ) (hd : d < n) (j : Fin n) : Fin n :=
  if j.val < d then j
  else if j.val = d then ⟨n - 1, by omega⟩
  else ⟨j.val - 1, by have := j.isLt; omega⟩

/-- Cyclic shift moving index `d` to `n - 1` and shifting `d+1..n-1` left by `1`. -/
def rotLast {n : ℕ} (d : ℕ) (hd : d < n) : Equiv.Perm (Fin n) where
  toFun := rotLastFun d hd
  invFun := rotLastInv d hd
  left_inv i := by
    ext; dsimp only [rotLastFun, rotLastInv]
    by_cases h1 : i.val < d
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : i.val + 1 < n
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte,
          show ¬ i.val + 1 < d by omega, show i.val + 1 ≠ d by omega]
        exact Nat.add_sub_cancel i.val 1
      · have hi_eq : i.val = n - 1 := by have := i.isLt; omega
        simp only [h1, h2, ↓reduceIte, ↓reduceDIte, lt_irrefl d]
        exact hi_eq.symm
  right_inv j := by
    ext; dsimp only [rotLastFun, rotLastInv]
    by_cases h1 : j.val < d
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : j.val = d
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, lt_irrefl d, show ¬ n - 1 < d by omega, show ¬ n - 1 + 1 < n by omega]
      · simp only [h1, h2, ↓reduceIte, show ¬ j.val - 1 < d by omega,
          show j.val - 1 + 1 < n by have := j.isLt; omega, ↓reduceDIte]
        have : 1 ≤ j.val := by omega
        exact Nat.sub_add_cancel this

lemma colSet_liftOne {n d : ℕ} (hd : d + 1 ≤ n) (π : Equiv.Perm (Fin n))
    (x : Finset (Fin d)) (t : ℕ) :
    colSet hd π (liftOne x) t = colSet (by omega : d ≤ n) π x (t + 1) := by
  ext y
  simp only [colSet, liftOne, liftZero, horizSet, vertSet, Finset.image_insert,
    Finset.image_image, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ((rfl | ⟨i, hi, rfl⟩) | ⟨j, ⟨h1, h2⟩, rfl⟩)
    · right; exact ⟨⟨d, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩
    · left; exact ⟨i, hi, rfl⟩
    · right; exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, ⟨h1, h2⟩, rfl⟩)
    · left; right; exact ⟨i, hi, rfl⟩
    · by_cases hjd : j.val = d
      · left; left; congr 1; ext; exact hjd
      · right; exact ⟨j, ⟨by omega, by omega⟩, rfl⟩

lemma colSet_liftZero {n d : ℕ} (hd : d + 1 ≤ n) (π : Equiv.Perm (Fin n))
    (x : Finset (Fin d)) {t : ℕ} (ht : t ≤ n - (d + 1)) :
    colSet hd π (liftZero x) t = colSet (by omega : d ≤ n) (π * rotLast d (by omega)) x t := by
  ext y
  simp only [colSet, liftZero, horizSet, vertSet, Finset.image_image,
    Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.Perm.mul_apply]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨j, ⟨h1, h2⟩, rfl⟩)
    · left; refine ⟨i, hi, ?_⟩
      show π (rotLastFun d (by omega) ⟨i.val, _⟩) = π ⟨i.val, _⟩
      congr 1; ext; dsimp only [rotLastFun]; rw [ite_eq_left i.isLt]
    · right; refine ⟨⟨j.val - 1, by have := j.isLt; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
      show π (rotLastFun d (by omega) ⟨j.val - 1, _⟩) = π j
      congr 1; ext; dsimp only [rotLastFun]
      have hnl : ¬ j.val - 1 < d := by omega
      have hlt : j.val - 1 + 1 < n := by have := j.isLt; omega
      rw [ite_eq_right hnl, dif_pos hlt]; dsimp; omega
  · rintro (⟨i, hi, rfl⟩ | ⟨j, ⟨h1, h2⟩, rfl⟩)
    · left; refine ⟨i, hi, ?_⟩
      show π ⟨i.val, _⟩ = π (rotLastFun d (by omega) ⟨i.val, _⟩)
      congr 1; ext; dsimp only [rotLastFun]; rw [ite_eq_left i.isLt]
    · right; refine ⟨⟨j.val + 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
      show π ⟨j.val + 1, _⟩ = π (rotLastFun d (by omega) j)
      congr 1; ext; dsimp only [rotLastFun]
      have hnl : ¬ j.val < d := by omega
      have hlt : j.val + 1 < n := by omega
      rw [ite_eq_right hnl, dif_pos hlt]

lemma occTime_liftOne {Ps : List FinPoset} {L n d w l : ℕ}
    (hd : d + 1 ≤ n) (hw : w + (d + 1) ≤ n) (F : Finset (Finset (Fin n)))
    (hl : ∀ A ∈ F, l ≤ A.card) (hl_w : l ≤ w) (hl_d : d + 1 ≤ l)
    (π : Equiv.Perm (Fin n)) (Q : Label Ps L) (x : Finset (Fin d)) :
    occTime hd hw F π Q (liftOne x) + 1 =
    occTime (by omega : d ≤ n) (by omega : w + d ≤ n) F π Q x := by
  have hge1 : 1 ≤ occTime (by omega : d ≤ n) (by omega : w + d ≤ n) F π Q x := by
    have h := occTime_ge_of_min_rank (by omega : d ≤ n) (by omega : w + d ≤ n) F hl hl_w π Q x
    have hx := x.card_le_univ; simp only [Fintype.card_fin] at hx
    omega
  apply le_antisymm
  · have hle : occTime hd hw F π Q (liftOne x) ≤
        occTime (by omega : d ≤ n) (by omega : w + d ≤ n) F π Q x - 1 := by
      rw [occTime_le_iff, colSet_liftOne hd π x]
      rw [show occTime (by omega : d ≤ n) (by omega : w + d ≤ n) F π Q x - 1 + 1 =
          occTime (by omega : d ≤ n) (by omega : w + d ≤ n) F π Q x by omega]
      exact occTime_spec (by omega : d ≤ n) (by omega : w + d ≤ n) F π Q x
    omega
  · rw [occTime_le_iff, ← colSet_liftOne hd π x]
    exact occTime_spec hd hw F π Q (liftOne x)

lemma occTime_liftZero {Ps : List FinPoset} {L n d w : ℕ}
    (hd : d + 1 ≤ n) (hw : w + (d + 1) ≤ n) (F : Finset (Finset (Fin n)))
    (π : Equiv.Perm (Fin n)) (Q : Label Ps L) (x : Finset (Fin d)) :
    occTime hd hw F π Q (liftZero x) =
    occTime (by omega : d ≤ n) (by omega : w + d ≤ n) F (π * rotLast d (by omega)) Q x := by
  apply le_antisymm
  · rw [occTime_le_iff]
    have ht : occTime (by omega : d ≤ n) (by omega : w + d ≤ n) F (π * rotLast d (by omega)) Q x ≤
        n - (d + 1) :=
      (occTime_le_cutoff (by omega : d ≤ n) (by omega : w + d ≤ n) F _ Q x).trans (by omega)
    rw [colSet_liftZero hd π x ht]
    exact occTime_spec (by omega : d ≤ n) (by omega : w + d ≤ n) F _ Q x
  · rw [occTime_le_iff]
    have ht : occTime hd hw F π Q (liftZero x) ≤ n - (d + 1) :=
      (occTime_le_cutoff hd hw F π Q (liftZero x)).trans (by omega)
    rw [← colSet_liftZero hd π x ht]
    exact occTime_spec hd hw F π Q (liftZero x)

/-- Projection on `ExtSpace` induced by fixing bit `d` to `0` (`liftZero`) or `1` (`liftOne`). -/
def projFace {Ps : List FinPoset} {L d : ℕ} (bit : Bool)
    (ω : ExtSpace (DataI Ps L (d + 1)) (DataK L (d + 1))) :
    ExtSpace (DataI Ps L d) (DataK L d) :=
  let lift := if bit then @liftOne d else @liftZero d
  (fun p => ω.1 ((p.1.1, lift p.1.2), (p.2.1, lift p.2.2)),
   fun p => ω.2 (p.1, lift p.2))

/-- Projection on `ExtSpace` induced by a coordinate permutation `σ : Perm (Fin d)`. -/
def projPerm {Ps : List FinPoset} {L d : ℕ} (σ : Equiv.Perm (Fin d))
    (ω : ExtSpace (DataI Ps L d) (DataK L d)) :
    ExtSpace (DataI Ps L d) (DataK L d) :=
  (fun p => ω.1 ((p.1.1, p.1.2.image σ), (p.2.1, p.2.2.image σ)),
   fun p => ω.2 (p.1, p.2.image σ))

lemma projFace_truncExt {Ps : List FinPoset} {L d : ℕ} (bit : Bool) (M : ℕ)
    (ω : ExtSpace (DataI Ps L (d + 1)) (DataK L (d + 1))) :
    projFace bit (truncExt M ω) = truncExt M (projFace bit ω) := rfl

lemma projPerm_truncExt {Ps : List FinPoset} {L d : ℕ} (σ : Equiv.Perm (Fin d)) (M : ℕ)
    (ω : ExtSpace (DataI Ps L d) (DataK L d)) :
    projPerm σ (truncExt M ω) = truncExt M (projPerm σ ω) := rfl

lemma projFace_sampleData {Ps : List FinPoset} {L n d w l : ℕ}
    (hd : d + 1 ≤ n) (hw : w + (d + 1) ≤ n) (F : Finset (Finset (Fin n)))
    (hl : ∀ A ∈ F, l ≤ A.card) (hl_w : l ≤ w) (hl_d : d + 1 ≤ l)
    (bit : Bool) (π : Equiv.Perm (Fin n)) :
    projFace bit (embedFin (sampleData (Ps := Ps) (L := L) hd hw F π)) =
    embedFin (sampleData (Ps := Ps) (L := L) (by omega : d ≤ n) (by omega : w + d ≤ n) F
      (if bit then π else π * rotLast d (by omega))) := by
  cases bit
  · refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
    · simp only [projFace, Bool.false_eq_true, ↓reduceIte, embedFin, sampleData]
      rw [occTime_liftZero hd hw F π p.1.1 p.1.2, occTime_liftZero hd hw F π p.2.1 p.2.2]
    · simp only [projFace, Bool.false_eq_true, ↓reduceIte, embedFin, sampleData]
      have ht : occTime (Ps := Ps) hd hw F π (.chain p.1) (liftZero p.2) ≤ n - (d + 1) :=
        (occTime_le_cutoff hd hw F π (.chain p.1) (liftZero p.2)).trans (by
          have hc : (liftZero p.2).card = p.2.card := Finset.card_image_of_injective _ (Fin.castSucc_injective d)
          omega)
      rw [colSet_liftZero hd π p.2 ht, occTime_liftZero hd hw F π (.chain p.1) p.2]
      exact decide_eq_decide.mpr Iff.rfl
  · refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
    · simp only [projFace, ↓reduceIte, embedFin, sampleData]
      have h1 := occTime_liftOne hd hw F hl hl_w hl_d π p.1.1 p.1.2
      have h2 := occTime_liftOne hd hw F hl hl_w hl_d π p.2.1 p.2.2
      congr 1; omega
    · simp only [projFace, ↓reduceIte, embedFin, sampleData]
      have h1 := occTime_liftOne (Ps := Ps) hd hw F hl hl_w hl_d π (.chain p.1) p.2
      rw [colSet_liftOne hd π p.2, h1]
      exact decide_eq_decide.mpr Iff.rfl

lemma projPerm_sampleData {Ps : List FinPoset} {L n d w : ℕ}
    (hd : d ≤ n) (hw : w + d ≤ n) (F : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin d)) (π : Equiv.Perm (Fin n)) :
    projPerm σ (embedFin (sampleData (Ps := Ps) (L := L) hd hw F π)) =
    embedFin (sampleData (Ps := Ps) (L := L) hd hw F (π * embedPerm hd σ)) := by
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · simp only [projPerm, embedFin, sampleData]
    rw [occTime_embedPerm hd hw F σ π p.1.1 p.1.2, occTime_embedPerm hd hw F σ π p.2.1 p.2.2]
  · simp only [projPerm, embedFin, sampleData]
    rw [colSet_embedPerm hd σ π p.2, occTime_embedPerm hd hw F σ π (.chain p.1) p.2]

end PosetConvergence
