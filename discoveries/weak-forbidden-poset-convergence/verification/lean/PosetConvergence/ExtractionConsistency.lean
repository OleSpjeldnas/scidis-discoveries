import PosetConvergence.ExtractionLimit

open scoped BigOperators ENNReal

namespace PosetConvergence

/-! ## Section 1 (Part 4): Limiting Consistency, Finite Drops, `τ`, and Conditional Bound (3) -/

/-- Absolute value of the finite part of an `EInt` (`0` at `±∞`). -/
def eintNatAbs (a : EInt) : ℕ :=
  match a with
  | ⊥ => 0
  | (b : WithTop ℤ) =>
    match b with
    | ⊤ => 0
    | (k : ℤ) => k.natAbs

/-- Maximum absolute value of all finite coordinates of `ω ∈ ExtSpace ι κ`. -/
def extRad {ι κ : Type*} [Fintype ι] (ω : ExtSpace ι κ) : ℕ :=
  Finset.univ.sup (fun i => eintNatAbs (ω.1 i))

/-- Finite-part radius bound: if `ω.1 i = (k : EInt)`, then `k.natAbs ≤ extRad ω`. -/
lemma eintNatAbs_le_extRad {ι κ : Type*} [Fintype ι] (ω : ExtSpace ι κ) (i : ι) {k : ℤ}
    (h : ω.1 i = (k : EInt)) : k.natAbs ≤ extRad ω := by
  have := Finset.le_sup (f := fun j => eintNatAbs (ω.1 j)) (Finset.mem_univ i)
  rw [h] at this; exact this

/-- Split a `tsum` of a nonnegative summable function into a finite set `S` and its complement. -/
lemma tsum_split_finset {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hnn : ∀ a, 0 ≤ f a) (hs : Summable f) (S : Finset α) :
    ∑' a, f a = (∑ a ∈ S, f a) + ∑' a, (if a ∉ S then f a else 0) := by
  have hs1 : Summable (fun a => if a ∈ S then f a else 0) :=
    Summable.of_nonneg_of_le (fun a => by by_cases h : a ∈ S <;> simp [h, hnn a])
      (fun a => by by_cases h : a ∈ S <;> simp [h, hnn a]) hs
  have hs2 : Summable (fun a => if a ∉ S then f a else 0) :=
    Summable.of_nonneg_of_le (fun a => by by_cases h : a ∈ S <;> simp [h, hnn a])
      (fun a => by by_cases h : a ∈ S <;> simp [h, hnn a]) hs
  have h1 : f = fun a => (if a ∈ S then f a else 0) + (if a ∉ S then f a else 0) :=
    funext fun a => by by_cases h : a ∈ S <;> simp [h]
  calc ∑' a, f a
      = ∑' a, ((if a ∈ S then f a else 0) + (if a ∉ S then f a else 0)) := congrArg tsum h1
    _ = (∑' a, if a ∈ S then f a else 0) + ∑' a, (if a ∉ S then f a else 0) := hs1.tsum_add hs2
    _ = (∑ a ∈ S, f a) + ∑' a, (if a ∉ S then f a else 0) := by
        congr 1
        rw [tsum_eq_sum (s := S) (fun a ha => if_neg (by simpa using ha))]
        exact Finset.sum_congr rfl (fun a ha => if_pos ha)

/-! ### 1. Uniqueness of PMFs from Truncated Marginals -/

/-- Two `PMF`s on `ExtSpace ι κ` that agree on every `M`-truncated atom are equal. -/
lemma pmf_eq_of_trunc_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (ν₁ ν₂ : PMF (ExtSpace ι κ))
    (heq : ∀ (M : ℕ) (ω₀ : ExtSpace ι κ), ω₀ ∈ extBox M →
      ∑' ω, (if truncExt M ω = ω₀ then (ν₁ ω).toReal else 0) =
      ∑' ω, (if truncExt M ω = ω₀ then (ν₂ ω).toReal else 0)) :
    ν₁ = ν₂ := by
  classical
  have hsumm : ∀ ν : PMF (ExtSpace ι κ), Summable (fun ω => (ν ω).toReal) := fun ν =>
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have htrunc_lim : ∀ (ν : PMF (ExtSpace ι κ)) (ω : ExtSpace ι κ),
      Filter.Tendsto (fun M => ∑' ω', if truncExt M ω' = truncExt M ω then (ν ω').toReal else 0)
        Filter.atTop (nhds (ν ω).toReal) := by
    intro ν ω
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hs := hsumm ν
    have htsum_eq : ∑' ω', (ν ω').toReal = 1 := by
      have := (ENNReal.tsum_toReal_eq (f := fun ω' => ν ω') (fun ω' => PMF.apply_ne_top _ ω')).symm
      rw [PMF.tsum_coe, ENNReal.toReal_one] at this; exact this
    have htend := hs.hasSum
    rw [HasSum, Metric.tendsto_nhds] at htend
    obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp (htend ε hε)
    let S := insert ω S₀
    have hS_tail : ∑' ω', (if ω' ∉ S then (ν ω').toReal else 0) < ε := by
      have hpart := tsum_split_finset (fun ω' => ENNReal.toReal_nonneg (a := ν ω')) hs S
      have hS_ge : ∑ ω' ∈ S₀, (ν ω').toReal ≤ ∑ ω' ∈ S, (ν ω').toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) (fun _ _ _ => ENNReal.toReal_nonneg)
      have hclose := hS₀ S₀ Finset.Subset.rfl
      rw [Real.dist_eq, abs_lt, htsum_eq] at hclose
      linarith
    -- Pick `M` larger than all finite coordinates in `S`.
    let M₀ : ℕ := S.sup extRad
    refine ⟨M₀ + 1, fun M hM => ?_⟩
    have hsep : ∀ ω' ∈ S, truncExt M ω' = truncExt M ω ↔ ω' = ω := by
      intro ω' hω'
      refine ⟨fun heq' => ?_, fun h => by rw [h]⟩
      have hfst : ∀ i, (truncExt M ω').1 i = (truncExt M ω).1 i :=
        fun i => congrFun (congrArg (fun z : ExtSpace ι κ => z.1) heq') i
      have hsnd := congrArg Prod.snd heq'
      change ω'.2 = ω.2 at hsnd
      refine Prod.ext (funext fun i => ?_) hsnd
      have hi := hfst i
      dsimp only [truncExt] at hi
      have hb1 : extRad ω' ≤ M₀ := Finset.le_sup hω'
      have hb2 : extRad ω ≤ M₀ := Finset.le_sup (Finset.mem_insert_self ω S₀)
      cases h1 : ω'.1 i using WithBot.recBotCoe with
      | bot =>
        cases h2 : ω.1 i using WithBot.recBotCoe with
        | bot => rfl
        | coe b2 =>
          cases b2 using WithTop.recTopCoe with
          | top => rw [h1, h2] at hi; exact (WithBot.bot_ne_coe hi).elim
          | coe k2 =>
            have hk2 : k2.natAbs ≤ M₀ := (eintNatAbs_le_extRad ω i h2).trans hb2
            have : (k2.natAbs : ℤ) = |k2| := Int.natCast_natAbs k2
            rw [h1, h2] at hi; dsimp only [truncEInt] at hi
            split_ifs at hi with c1 c2
            · omega
            · exact (WithBot.bot_ne_coe hi).elim
            · exact (WithBot.bot_ne_coe hi).elim
      | coe b1 =>
        cases b1 using WithTop.recTopCoe with
        | top =>
          cases h2 : ω.1 i using WithBot.recBotCoe with
          | bot => rw [h1, h2] at hi; exact (WithBot.coe_ne_bot hi).elim
          | coe b2 =>
            cases b2 using WithTop.recTopCoe with
            | top => rfl
            | coe k2 =>
              have hk2 : k2.natAbs ≤ M₀ := (eintNatAbs_le_extRad ω i h2).trans hb2
              have : (k2.natAbs : ℤ) = |k2| := Int.natCast_natAbs k2
              rw [h1, h2] at hi; dsimp only [truncEInt] at hi
              split_ifs at hi with c1 c2
              · exact (WithBot.coe_ne_bot hi).elim
              · omega
              · exact (WithTop.top_ne_coe (WithBot.coe_injective hi)).elim
        | coe k1 =>
          have hk1 : k1.natAbs ≤ M₀ := (eintNatAbs_le_extRad ω' i h1).trans hb1
          have hka1 : (k1.natAbs : ℤ) = |k1| := Int.natCast_natAbs k1
          cases h2 : ω.1 i using WithBot.recBotCoe with
          | bot =>
            rw [h1, h2] at hi; dsimp only [truncEInt] at hi
            split_ifs at hi with c1 c2
            · omega
            · exact (WithBot.coe_ne_bot hi).elim
            · exact (WithBot.coe_ne_bot hi).elim
          | coe b2 =>
            cases b2 using WithTop.recTopCoe with
            | top =>
              rw [h1, h2] at hi; dsimp only [truncEInt] at hi
              split_ifs at hi with c1 c2
              · exact (WithBot.bot_ne_coe hi).elim
              · omega
              · exact (WithTop.coe_ne_top (WithBot.coe_injective hi)).elim
            | coe k2 =>
              have hk2 : k2.natAbs ≤ M₀ := (eintNatAbs_le_extRad ω i h2).trans hb2
              have hka2 : (k2.natAbs : ℤ) = |k2| := Int.natCast_natAbs k2
              rw [h1, h2] at hi; dsimp only [truncEInt] at hi
              rw [ite_eq_right (by omega : ¬ k1 < -(M : ℤ)), ite_eq_right (by omega : ¬ (M : ℤ) < k1),
                  ite_eq_right (by omega : ¬ k2 < -(M : ℤ)), ite_eq_right (by omega : ¬ (M : ℤ) < k2)] at hi
              exact hi
    have hge : (ν ω).toReal ≤ ∑' ω', if truncExt M ω' = truncExt M ω then (ν ω').toReal else 0 := by
      have hs1 : Summable (fun ω' => if truncExt M ω' = truncExt M ω then (ν ω').toReal else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs; exact le_rfl; exact ENNReal.toReal_nonneg) hs
      have := hs1.le_tsum ω (fun _ _ => by split_ifs <;> positivity)
      simpa using this
    have hle : ∑' ω', (if truncExt M ω' = truncExt M ω then (ν ω').toReal else 0) ≤
        (ν ω).toReal + ∑' ω', (if ω' ∉ S then (ν ω').toReal else 0) := by
      have hs1 : Summable (fun ω' => if truncExt M ω' = truncExt M ω then (ν ω').toReal else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun ω' => by by_cases h : truncExt M ω' = truncExt M ω <;> simp [h, ENNReal.toReal_nonneg]) hs
      have hs2 : Summable (fun ω' => if ω' ∉ S then (ν ω').toReal else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun ω' => by by_cases h : ω' ∉ S <;> simp [h, ENNReal.toReal_nonneg]) hs
      have hs_eq : Summable (fun ω' => if ω' = ω then (ν ω').toReal else 0) :=
        summable_of_ne_finset_zero (s := {ω}) (fun ω' hω' => by
          rw [Finset.mem_singleton] at hω'; exact if_neg hω')
      have hpw : ∀ ω', (if truncExt M ω' = truncExt M ω then (ν ω').toReal else 0) ≤
          (if ω' = ω then (ν ω').toReal else 0) + (if ω' ∉ S then (ν ω').toReal else 0) := by
        intro ω'
        by_cases hω'S : ω' ∈ S
        · by_cases heq' : ω' = ω
          · subst heq'; rw [if_pos rfl, if_pos rfl]
            linarith [show 0 ≤ (if ω' ∉ S then (ν ω').toReal else 0) by split_ifs <;> positivity]
          · have hnt : truncExt M ω' ≠ truncExt M ω := fun h => heq' ((hsep ω' hω'S).mp h)
            simp [hnt, heq', hω'S]
        · by_cases htr : truncExt M ω' = truncExt M ω
          · by_cases heq' : ω' = ω
            · exact (hω'S (heq' ▸ Finset.mem_insert_self ω S₀)).elim
            · rw [if_pos htr, if_neg heq', if_pos hω'S, zero_add]
          · rw [if_neg htr]; split_ifs <;> positivity
      calc ∑' ω', (if truncExt M ω' = truncExt M ω then (ν ω').toReal else 0)
          ≤ ∑' ω', ((if ω' = ω then (ν ω').toReal else 0) + (if ω' ∉ S then (ν ω').toReal else 0)) :=
            hs1.tsum_le_tsum hpw (hs_eq.add hs2)
        _ = (∑' ω', if ω' = ω then (ν ω').toReal else 0) +
            ∑' ω', (if ω' ∉ S then (ν ω').toReal else 0) := hs_eq.tsum_add hs2
        _ = (ν ω).toReal + ∑' ω', (if ω' ∉ S then (ν ω').toReal else 0) := by
            congr 1; simp [tsum_ite_eq]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  ext ω
  have h1 := htrunc_lim ν₁ ω
  have h2 := htrunc_lim ν₂ ω
  have hfun : (fun M => ∑' ω', if truncExt M ω' = truncExt M ω then (ν₁ ω').toReal else 0) =
      (fun M => ∑' ω', if truncExt M ω' = truncExt M ω then (ν₂ ω').toReal else 0) :=
    funext fun M => heq M (truncExt M ω) (truncExt_mem_extBox M ω)
  rw [hfun] at h1
  have hr : (ν₁ ω).toReal = (ν₂ ω).toReal := tendsto_nhds_unique h1 h2
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hr

/-- Pushforward equality criterion: if `f` commutes with `truncExt M`, and the truncated
probabilities match, then `ν₁.map f = ν₂`. -/
lemma pmf_map_eq_of_trunc_eq {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [DecidableEq ι₁] [DecidableEq κ₁]
    [Fintype ι₂] [Fintype κ₂] [DecidableEq ι₂] [DecidableEq κ₂]
    (ν₁ : PMF (ExtSpace ι₁ κ₁)) (ν₂ : PMF (ExtSpace ι₂ κ₂))
    (f : ExtSpace ι₁ κ₁ → ExtSpace ι₂ κ₂)
    (heq : ∀ (M : ℕ) (ω₀ : ExtSpace ι₂ κ₂), ω₀ ∈ extBox M →
      ∑' ω, (if truncExt M (f ω) = ω₀ then (ν₁ ω).toReal else 0) =
      ∑' ω', (if truncExt M ω' = ω₀ then (ν₂ ω').toReal else 0)) :
    ν₁.map f = ν₂ := by
  refine pmf_eq_of_trunc_eq (ν₁.map f) ν₂ (fun M ω₀ hω₀ => ?_)
  rw [← heq M ω₀ hω₀]
  have hL : ∑' ω', (if truncExt M ω' = ω₀ then ((ν₁.map f) ω').toReal else 0) =
      (∑' ω', if truncExt M ω' = ω₀ then (ν₁.map f) ω' else 0).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun ω' => by split_ifs; exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top)]
    exact tsum_congr (fun ω' => by by_cases h : truncExt M ω' = ω₀ <;> simp [h])
  have hR : ∑' ω, (if truncExt M (f ω) = ω₀ then (ν₁ ω).toReal else 0) =
      (∑' ω, if truncExt M (f ω) = ω₀ then ν₁ ω else 0).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun ω => by split_ifs; exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top)]
    exact tsum_congr (fun ω => by by_cases h : truncExt M (f ω) = ω₀ <;> simp [h])
  rw [hL, hR]; congr 1
  have hstep1 : ∀ ω', (if truncExt M ω' = ω₀ then (ν₁.map f) ω' else 0) =
      ∑' ω, if truncExt M ω' = ω₀ ∧ ω' = f ω then ν₁ ω else 0 := fun ω' => by
    by_cases h : truncExt M ω' = ω₀
    · rw [if_pos h, PMF.map_apply]
      refine tsum_congr (fun ω => ?_)
      by_cases hf : ω' = f ω
      · rw [if_pos hf, if_pos ⟨h, hf⟩]
      · rw [if_neg hf, if_neg (fun hc => hf hc.2)]
    · rw [if_neg h]; symm
      exact (tsum_congr (fun ω => if_neg (fun hc => h hc.1))).trans tsum_zero
  have hstep2 : ∀ ω, (∑' ω', if truncExt M ω' = ω₀ ∧ ω' = f ω then ν₁ ω else 0) =
      if truncExt M (f ω) = ω₀ then ν₁ ω else 0 := fun ω => by
    by_cases h : truncExt M (f ω) = ω₀
    · rw [if_pos h, tsum_eq_single (f ω) (fun ω' hne => if_neg fun hc => hne hc.2), if_pos ⟨h, rfl⟩]
    · rw [if_neg h]
      exact (tsum_congr (fun ω' => if_neg fun hc : truncExt M ω' = ω₀ ∧ ω' = f ω => h (hc.2 ▸ hc.1))).trans tsum_zero
  calc ∑' ω', (if truncExt M ω' = ω₀ then (ν₁.map f) ω' else 0)
      = ∑' ω', ∑' ω, (if truncExt M ω' = ω₀ ∧ ω' = f ω then ν₁ ω else 0) := tsum_congr hstep1
    _ = ∑' ω, ∑' ω', (if truncExt M ω' = ω₀ ∧ ω' = f ω then ν₁ ω else 0) := ENNReal.tsum_comm
    _ = ∑' ω, (if truncExt M (f ω) = ω₀ then ν₁ ω else 0) := tsum_congr hstep2

/-! ### 2. Extended Integer Helpers and `τ` -/

/-- Whether an `EInt` is a finite integer. -/
def eintIsFin (a : EInt) : Bool :=
  match a with
  | ⊥ => false
  | (b : WithTop ℤ) =>
    match b with
    | ⊤ => false
    | (_ : ℤ) => true

/-- Extract the integer value of an `EInt` (defaulting to `0` at `±∞`). -/
def eintToInt (a : EInt) : ℤ :=
  match a with
  | ⊥ => 0
  | (b : WithTop ℤ) =>
    match b with
    | ⊤ => 0
    | (k : ℤ) => k

/-- Relation type of a pair difference: `some false` (`-∞`), `none` (finite), `some true` (`+∞`). -/
def eintRel (a : EInt) : Option Bool :=
  match a with
  | ⊥ => some false
  | (b : WithTop ℤ) =>
    match b with
    | ⊤ => some true
    | (_ : ℤ) => none

lemma eintRel_eq_none_iff (a : EInt) : eintRel a = none ↔ ∃ k : ℤ, a = (k : EInt) := by
  cases a using WithBot.recBotCoe with
  | bot =>
    constructor
    · intro h; simp [eintRel] at h
    · rintro ⟨_, hk⟩; exact (WithBot.bot_ne_coe hk).elim
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top =>
      constructor
      · intro h; simp [eintRel] at h
      · rintro ⟨_, hk⟩; exact (WithTop.top_ne_coe (WithBot.coe_injective hk)).elim
    | coe k => exact ⟨fun _ => ⟨k, rfl⟩, fun _ => rfl⟩

lemma eintRel_eq_some_false_iff (a : EInt) : eintRel a = some false ↔ a = ⊥ := by
  cases a using WithBot.recBotCoe with
  | bot => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top =>
      constructor
      · intro h; simp [eintRel] at h
      · intro h; simp at h
    | coe k =>
      constructor
      · intro h; simp [eintRel] at h
      · intro h; simp at h

lemma eintRel_eq_some_true_iff (a : EInt) : eintRel a = some true ↔ a = ⊤ := by
  cases a using WithBot.recBotCoe with
  | bot =>
    constructor
    · intro h; simp [eintRel] at h
    · intro h; simp at h
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | coe k =>
      constructor
      · intro h; simp [eintRel] at h
      · intro h; exact (WithTop.coe_ne_top (WithBot.coe_injective h)).elim

lemma eint_coe_injective {k₁ k₂ : ℤ} (h : (k₁ : EInt) = (k₂ : EInt)) : k₁ = k₂ :=
  WithTop.coe_injective (WithBot.coe_injective h)

lemma eint_coe_lt_coe_iff (a b : ℤ) : ((a : EInt) < (b : EInt)) ↔ a < b := by
  constructor
  · intro h; exact WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp h)
  · intro h; exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr h)

lemma eint_coe_le_coe_iff (a b : ℤ) : ((a : EInt) ≤ (b : EInt)) ↔ a ≤ b := by
  constructor
  · intro h; exact WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp h)
  · intro h; exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr h)

/-- Ordered-partition type recording `-∞ / finite / +∞` between all pairs of labels. -/
abbrev TauType (Ps : List FinPoset) (L : ℕ) : Type :=
  Label Ps L × Label Ps L → Option Bool

/-- Read the ordered partition `τ` from column `∅`. -/
def tauOf {Ps : List FinPoset} {L d : ℕ}
    (ω : ExtSpace (DataI Ps L d) (DataK L d)) : TauType Ps L :=
  fun p => eintRel (ω.1 ((p.1, ∅), (p.2, ∅)))

lemma tauOf_truncExt {Ps : List FinPoset} {L d M : ℕ}
    (ω : ExtSpace (DataI Ps L d) (DataK L d)) :
    ∀ p, (eintRel (ω.1 ((p.1, ∅), (p.2, ∅))) = none →
          (∃ k : ℤ, |k| ≤ (M : ℤ) ∧ ω.1 ((p.1, ∅), (p.2, ∅)) = (k : EInt)) →
          tauOf (truncExt M ω) p = none) := by
  rintro p _ ⟨k, hk, heq⟩
  dsimp only [tauOf, truncExt]
  rw [heq]
  change eintRel (if k < -(M : ℤ) then (⊥ : EInt) else if (M : ℤ) < k then ⊤ else (k : EInt)) = none
  rw [abs_le] at hk
  rw [ite_eq_right (by omega : ¬ k < -(M : ℤ)), ite_eq_right (by omega : ¬ (M : ℤ) < k)]
  rfl

/-! ### 3. Coordinate Projections `projCol` and `projEdge` -/

/-- Project column `x : Finset (Fin d)` of dimension `d` down to dimension `0`. -/
def projCol {Ps : List FinPoset} {L d : ℕ} (x : Finset (Fin d))
    (ω : ExtSpace (DataI Ps L d) (DataK L d)) :
    ExtSpace (DataI Ps L 0) (DataK L 0) :=
  (fun p => ω.1 ((p.1.1, x), (p.2.1, x)),
   fun p => ω.2 (p.1, x))

/-- Project edge `(x, insert i x)` (with `i ∉ x`) of dimension `d` down to dimension `1`. -/
def projEdge {Ps : List FinPoset} {L d : ℕ} (x : Finset (Fin d)) (i : Fin d)
    (ω : ExtSpace (DataI Ps L d) (DataK L d)) :
    ExtSpace (DataI Ps L 1) (DataK L 1) :=
  let lift : Finset (Fin 1) → Finset (Fin d) := fun z =>
    if (0 : Fin 1) ∈ z then insert i x else x
  (fun p => ω.1 ((p.1.1, lift p.1.2), (p.2.1, lift p.2.2)),
   fun p => ω.2 (p.1, lift p.2))

lemma lift_proj_eq {d : ℕ} (x : Finset (Fin (d + 1))) :
    (if decide (Fin.last d ∈ x) then @liftOne d (Finset.univ.filter (fun j : Fin d => j.castSucc ∈ x))
     else @liftZero d (Finset.univ.filter (fun j : Fin d => j.castSucc ∈ x))) = x := by
  ext j
  by_cases hlast : Fin.last d ∈ x
  · rw [if_pos (decide_eq_true hlast)]
    simp only [liftOne, liftZero, Finset.mem_insert, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact hlast
      · exact hk
    · intro hj
      by_cases hje : j = Fin.last d
      · left; exact hje
      · right
        have hlt : j.val < d := by have := j.isLt; have : j.val ≠ d := fun h => hje (Fin.ext h); omega
        exact ⟨⟨j.val, hlt⟩, by show (⟨j.val, hlt⟩ : Fin d).castSucc ∈ x; exact hj, Fin.ext rfl⟩
  · rw [if_neg (by simp [hlast])]
    simp only [liftZero, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hj
      have hne : j ≠ Fin.last d := fun h => hlast (h ▸ hj)
      have hlt : j.val < d := by have := j.isLt; have : j.val ≠ d := fun h => hne (Fin.ext h); omega
      exact ⟨⟨j.val, hlt⟩, by show (⟨j.val, hlt⟩ : Fin d).castSucc ∈ x; exact hj, Fin.ext rfl⟩

lemma projCol_eq_projFace_comp {Ps : List FinPoset} {L d : ℕ}
    (x : Finset (Fin (d + 1))) (ω : ExtSpace (DataI Ps L (d + 1)) (DataK L (d + 1))) :
    projCol x ω =
    projCol (Finset.univ.filter (fun j : Fin d => j.castSucc ∈ x))
      (projFace (decide (Fin.last d ∈ x)) ω) := by
  have hl := lift_proj_eq x
  have h1 : (if decide (Fin.last d ∈ x) then @liftOne d else @liftZero d)
      (Finset.univ.filter (fun j : Fin d => j.castSucc ∈ x)) = x := by
    cases h : decide (Fin.last d ∈ x) <;> simpa [h] using hl
  exact Prod.ext (funext fun p => by dsimp only [projCol, projFace]; rw [h1])
    (funext fun p => by dsimp only [projCol, projFace]; rw [h1])

lemma projEdge_eq_projFace_comp {Ps : List FinPoset} {L d : ℕ}
    (x : Finset (Fin (d + 1))) (i : Fin (d + 1)) (hi : i ∉ x)
    (hne : i ≠ Fin.last d)
    (ω : ExtSpace (DataI Ps L (d + 1)) (DataK L (d + 1))) :
    projEdge x i ω =
    projEdge (Finset.univ.filter (fun j : Fin d => j.castSucc ∈ x))
      ⟨i.val, by have := i.isLt; have : i.val ≠ d := fun h => hne (Fin.ext h); omega⟩
      (projFace (decide (Fin.last d ∈ x)) ω) := by
  let x' : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => j.castSucc ∈ x)
  let i' : Fin d := ⟨i.val, by have := i.isLt; have : i.val ≠ d := fun h => hne (Fin.ext h); omega⟩
  have hcast : i'.castSucc = i := Fin.ext rfl
  have hl_x : (if decide (Fin.last d ∈ x) then @liftOne d x' else @liftZero d x') = x := lift_proj_eq x
  have hl_ins : (if decide (Fin.last d ∈ x) then @liftOne d (insert i' x') else @liftZero d (insert i' x')) =
      insert i x := by
    by_cases hlast : Fin.last d ∈ x
    · rw [if_pos (decide_eq_true hlast)]
      have hx' : insert (Fin.last d) (x'.image Fin.castSucc) = x := by
        simpa [hlast, liftOne, liftZero] using hl_x
      simp only [liftOne, liftZero, Finset.image_insert, hcast]
      rw [Finset.insert_comm, hx']
    · rw [if_neg (by simp [hlast])]
      have hx' : x'.image Fin.castSucc = x := by
        simpa [hlast, liftZero] using hl_x
      simp only [liftZero, Finset.image_insert, hcast, hx']
  have hlift : ∀ z : Finset (Fin 1),
      (if decide (Fin.last d ∈ x) then @liftOne d else @liftZero d)
        (if (0 : Fin 1) ∈ z then insert i' x' else x') =
      (if (0 : Fin 1) ∈ z then insert i x else x) := by
    intro z; by_cases hz : (0 : Fin 1) ∈ z
    · rw [if_pos hz, if_pos hz]
      cases h : decide (Fin.last d ∈ x) <;> simpa [h] using hl_ins
    · rw [if_neg hz, if_neg hz]
      cases h : decide (Fin.last d ∈ x) <;> simpa [h] using hl_x
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · dsimp only [projEdge, projFace]
    rw [hlift p.1.2, hlift p.2.2]
  · dsimp only [projEdge, projFace]
    rw [hlift p.2]

lemma projEdge_eq_projPerm_comp {Ps : List FinPoset} {L d : ℕ}
    (x : Finset (Fin d)) (i : Fin d) (σ : Equiv.Perm (Fin d))
    (ω : ExtSpace (DataI Ps L d) (DataK L d)) :
    projEdge (x.image σ) (σ i) ω = projEdge x i (projPerm σ ω) := by
  have hlift : ∀ z : Finset (Fin 1),
      (if (0 : Fin 1) ∈ z then insert (σ i) (x.image σ) else x.image σ) =
      (if (0 : Fin 1) ∈ z then insert i x else x).image σ := by
    intro z; by_cases hz : (0 : Fin 1) ∈ z <;> simp [hz, Finset.image_insert]
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · dsimp only [projEdge, projPerm]; rw [hlift p.1.2, hlift p.2.2]
  · dsimp only [projEdge, projPerm]; rw [hlift p.2]

/-- Convenience: any `PMF` family consistent under `projFace` and `projPerm` is also
consistent under `projCol` and `projEdge`. -/
lemma projCol_map_eq {Ps : List FinPoset} {L : ℕ}
    (ν : ∀ d : ℕ, PMF (ExtSpace (DataI Ps L d) (DataK L d)))
    (hface : ∀ d bit, (ν (d + 1)).map (projFace bit) = ν d) :
    ∀ d (x : Finset (Fin d)), (ν d).map (projCol x) = ν 0 := by
  intro d
  induction d with
  | zero =>
    intro x
    have hx : x = ∅ := Finset.eq_empty_of_isEmpty x
    subst hx
    have hid : projCol (Ps := Ps) (L := L) (∅ : Finset (Fin 0)) = id := by
      funext ω; refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
      · simp only [projCol, id]
        have h1 : p.1.2 = ∅ := Finset.eq_empty_of_isEmpty p.1.2
        have h2 : p.2.2 = ∅ := Finset.eq_empty_of_isEmpty p.2.2
        exact congrArg ω.1 (Prod.ext (Prod.ext rfl h1.symm) (Prod.ext rfl h2.symm))
      · simp only [projCol, id]
        exact congrArg ω.2 (Prod.ext rfl (Finset.eq_empty_of_isEmpty p.2).symm)
    rw [hid, PMF.map_id]
  | succ d ih =>
    intro x
    have hfun : projCol (Ps := Ps) (L := L) x =
        projCol (Finset.univ.filter (fun j : Fin d => j.castSucc ∈ x)) ∘
        projFace (decide (Fin.last d ∈ x)) :=
      funext (projCol_eq_projFace_comp x)
    rw [hfun, ← PMF.map_comp, hface d _, ih _]

lemma projEdge_map_eq {Ps : List FinPoset} {L : ℕ}
    (ν : ∀ d : ℕ, PMF (ExtSpace (DataI Ps L d) (DataK L d)))
    (hface : ∀ d bit, (ν (d + 1)).map (projFace bit) = ν d)
    (hperm : ∀ d (σ : Equiv.Perm (Fin d)), (ν d).map (projPerm σ) = ν d) :
    ∀ d (x : Finset (Fin d)) (i : Fin d), i ∉ x → (ν d).map (projEdge x i) = ν 1 := by
  intro d
  induction d with
  | zero => intro _ i; exact Fin.elim0 i
  | succ d ih =>
    intro x i hi
    cases d with
    | zero =>
      have hi0 : i = 0 := Fin.eq_zero i
      have hx0 : x = ∅ := by
        ext j; simp only [Finset.notMem_empty, iff_false]
        rw [Fin.eq_zero j, ← hi0]; exact hi
      subst hi0; subst hx0
      have hid : projEdge (Ps := Ps) (L := L) (∅ : Finset (Fin 1)) (0 : Fin 1) = id := by
        funext ω
        have hlift : ∀ z : Finset (Fin 1), (if (0 : Fin 1) ∈ z then insert (0 : Fin 1) ∅ else ∅) = z := by
          intro z; ext j; rw [Fin.eq_zero j]; by_cases h : (0 : Fin 1) ∈ z <;> simp [h]
        refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
        · simp only [projEdge, id]; change ω.1 ((p.1.1, _), (p.2.1, _)) = _
          rw [hlift p.1.2, hlift p.2.2]
        · simp only [projEdge, id]; change ω.2 (p.1, _) = _
          rw [hlift p.2]
      rw [hid, PMF.map_id]
    | succ d' =>
      by_cases hne : i ≠ Fin.last (d' + 1)
      · have hfun : projEdge (Ps := Ps) (L := L) x i =
            projEdge (Finset.univ.filter (fun j : Fin (d' + 1) => j.castSucc ∈ x))
              ⟨i.val, by have := i.isLt; have : i.val ≠ d' + 1 := fun h => hne (Fin.ext h); omega⟩ ∘
            projFace (decide (Fin.last (d' + 1) ∈ x)) :=
          funext (projEdge_eq_projFace_comp x i hi hne)
        have hi' : (⟨i.val, by have := i.isLt; have : i.val ≠ d' + 1 := fun h => hne (Fin.ext h); omega⟩ :
            Fin (d' + 1)) ∉ Finset.univ.filter (fun j : Fin (d' + 1) => j.castSucc ∈ x) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hi
        rw [hfun, ← PMF.map_comp, hface (d' + 1) _, ih _ _ hi']
      · push Not at hne; subst hne
        let σ : Equiv.Perm (Fin (d' + 2)) := Equiv.swap 0 (Fin.last (d' + 1))
        have hσ_last : σ (Fin.last (d' + 1)) = 0 := Equiv.swap_apply_right _ _
        have hσ_ne : (0 : Fin (d' + 2)) ≠ Fin.last (d' + 1) := by
          intro h; have := congrArg Fin.val h; simp at this
        have hswap_eq : x = (x.image σ).image σ := by
          ext j; simp only [Finset.mem_image]
          constructor
          · intro hj; exact ⟨σ j, ⟨j, hj, rfl⟩, Equiv.swap_apply_self _ _ _⟩
          · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; simpa [σ] using hb
        have hfun : projEdge (Ps := Ps) (L := L) x (Fin.last (d' + 1)) =
            projEdge (x.image σ) 0 ∘ projPerm σ := by
          funext ω
          have h1 := projEdge_eq_projPerm_comp (Ps := Ps) (L := L) (x.image σ) 0 σ ω
          rw [← hswap_eq] at h1
          have hσ0 : σ 0 = Fin.last (d' + 1) := Equiv.swap_apply_left _ _
          rw [hσ0] at h1
          exact h1
        have h0_notin : (0 : Fin (d' + 2)) ∉ x.image σ := by
          intro hm; obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hm
          have : j = Fin.last (d' + 1) := by
            have := congrArg σ hjeq
            simpa [σ] using this
          exact hi (this ▸ hj)
        have hfun2 : projEdge (Ps := Ps) (L := L) (x.image σ) 0 =
            projEdge (Finset.univ.filter (fun j : Fin (d' + 1) => j.castSucc ∈ x.image σ))
              ⟨0, Nat.succ_pos _⟩ ∘
            projFace (decide (Fin.last (d' + 1) ∈ x.image σ)) :=
          funext (projEdge_eq_projFace_comp (x.image σ) 0 h0_notin hσ_ne)
        have hi' : (⟨0, Nat.succ_pos _⟩ : Fin (d' + 1)) ∉
            Finset.univ.filter (fun j : Fin (d' + 1) => j.castSucc ∈ x.image σ) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact h0_notin
        rw [hfun, ← PMF.map_comp, hperm (d' + 2) σ, hfun2, ← PMF.map_comp, hface (d' + 1) _, ih _ _ hi']

/-! ### 4. Event-pushforward helper for `PMF.map` -/

lemma pmf_map_prob_eq {α β : Type*} [Countable α] [Countable β]
    (ν : PMF α) (f : α → β) (P : β → Prop) [DecidablePred P] :
    ∑' b, (if P b then (ν.map f b).toReal else 0) =
    ∑' a, (if P (f a) then (ν a).toReal else 0) := by
  classical
  have h1 : ∀ b, (if P b then (ν.map f b).toReal else 0) =
      (if P b then ν.map f b else 0).toReal := fun b => by split_ifs <;> simp
  have h2 : ∀ a, (if P (f a) then (ν a).toReal else 0) =
      (if P (f a) then ν a else 0).toReal := fun a => by split_ifs <;> simp
  simp_rw [h1, h2]
  rw [← ENNReal.tsum_toReal_eq (fun b => by split_ifs; exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top),
    ← ENNReal.tsum_toReal_eq (fun a => by split_ifs; exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top)]
  congr 1
  simp_rw [PMF.map_apply]
  have hpull : ∀ b, (if P b then ∑' a, if b = f a then ν a else 0 else 0) =
      ∑' a, if P b ∧ b = f a then ν a else 0 := by
    intro b; by_cases h : P b <;> simp [h]
  simp_rw [hpull]
  rw [ENNReal.tsum_comm]
  congr 1; funext a
  by_cases h : P (f a)
  · simp only [h, ↓reduceIte]
    rw [tsum_eq_single (f a)]
    · simp [h]
    · intro b hne; simp [hne]
  · simp only [h, ↓reduceIte]
    exact ENNReal.tsum_eq_zero.mpr (fun b => by
      by_cases heq : b = f a
      · subst heq; simp [h]
      · simp [heq])

lemma pmf_map_expect_eq {α β : Type*} [Countable α] [Countable β]
    (ν : PMF α) (f : α → β) (g : β → ℝ) (hg_nn : ∀ b, 0 ≤ g b)
    (hsum : Summable (fun b => (ν.map f b).toReal * g b)) :
    ∑' b, (ν.map f b).toReal * g b =
    ∑' a, (ν a).toReal * g (f a) := by
  classical
  have htoR : ∀ b, (ν.map f b).toReal * g b = (ν.map f b * ENNReal.ofReal (g b)).toReal := fun b => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg_nn b)]
  have htoRa : ∀ a, (ν a).toReal * g (f a) = (ν a * ENNReal.ofReal (g (f a))).toReal := fun a => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg_nn (f a))]
  have henn_eq : ∑' b, ν.map f b * ENNReal.ofReal (g b) =
      ∑' a, ν a * ENNReal.ofReal (g (f a)) := by
    simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    congr 1; funext a
    rw [tsum_eq_single (f a)]
    · simp
    · intro b hne; simp [hne]
  have hfin_b : ∑' b, ν.map f b * ENNReal.ofReal (g b) ≠ ⊤ := by
    have := ENNReal.ofReal_tsum_of_nonneg (fun b => mul_nonneg ENNReal.toReal_nonneg (hg_nn b)) hsum
    have hmatch : (fun b => ENNReal.ofReal ((ν.map f b).toReal * g b)) =
        (fun b => ν.map f b * ENNReal.ofReal (g b)) := funext fun b => by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    rw [hmatch] at this
    rw [← this]; exact ENNReal.ofReal_ne_top
  have hfin_a : ∑' a, ν a * ENNReal.ofReal (g (f a)) ≠ ⊤ := henn_eq ▸ hfin_b
  simp_rw [htoR, htoRa]
  rw [← ENNReal.tsum_toReal_eq (fun b => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top),
    ← ENNReal.tsum_toReal_eq (fun a => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top),
    henn_eq]

/-! ### 5. Conditional Law `condPMF` and Expected Drop Bound (3) -/

/-- Condition a `PMF` on an event `E` of positive probability. -/
noncomputable def condPMF {α : Type*} [Countable α] (ν : PMF α) (E : α → Prop)
    [DecidablePred E] (hpos : 0 < ∑' a, if E a then (ν a).toReal else 0) : PMF α :=
  let p := ∑' a, if E a then ν a else 0
  have hp_ne0 : p ≠ 0 := by
    intro h0; apply hpos.ne'
    have := (ENNReal.tsum_toReal_eq (f := fun a => if E a then ν a else 0)
      (fun a => by split_ifs; exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top)).symm
    have hmatch : (fun a => (if E a then ν a else 0).toReal) =
        (fun a => if E a then (ν a).toReal else 0) := funext fun a => by split_ifs <;> simp
    rw [hmatch] at this
    exact (by simpa [this] using congrArg ENNReal.toReal h0 : ∑' a, (if E a then (ν a).toReal else 0) = 0)
  have hp_netop : p ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc p ≤ ∑' a, ν a := ENNReal.tsum_le_tsum (fun a => by split_ifs; exact le_rfl; exact bot_le)
      _ = 1 := PMF.tsum_coe ν
  ⟨fun a => (if E a then ν a else 0) / p, by
    have hsum : ∑' a, (if E a then ν a else 0) / p = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_inv_cancel hp_ne0 hp_netop
    exact hsum ▸ CompleteLattice.summable.hasSum⟩

lemma condPMF_toReal {α : Type*} [Countable α] (ν : PMF α) (E : α → Prop)
    [DecidablePred E] (hpos : 0 < ∑' a, if E a then (ν a).toReal else 0) (a : α) :
    (condPMF ν E hpos a).toReal =
    (if E a then (ν a).toReal else 0) / (∑' x, if E x then (ν x).toReal else 0) := by
  change ((if E a then ν a else 0) / ∑' x, if E x then ν x else 0).toReal = _
  rw [ENNReal.toReal_div]
  congr 1
  · split_ifs <;> simp
  · rw [ENNReal.tsum_toReal_eq (fun x => by split_ifs; exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top)]
    congr 1; funext x; split_ifs <;> simp

lemma condPMF_ne_zero {α : Type*} [Countable α] (ν : PMF α) (E : α → Prop)
    [DecidablePred E] (hpos : 0 < ∑' a, if E a then (ν a).toReal else 0)
    {a : α} (ha : condPMF ν E hpos a ≠ 0) : ν a ≠ 0 ∧ E a := by
  have hr : 0 < (condPMF ν E hpos a).toReal := ENNReal.toReal_pos ha (PMF.apply_ne_top _ _)
  rw [condPMF_toReal] at hr
  by_cases hE : E a
  · refine ⟨?_, hE⟩
    simp only [hE, ↓reduceIte] at hr
    intro h0; simp [h0] at hr
  · simp [hE] at hr

lemma condPMF_map_eq {α β : Type*} [Countable α] [Countable β]
    (ν₁ : PMF α) (ν₂ : PMF β) (f : α → β)
    (E₁ : α → Prop) [DecidablePred E₁]
    (E₂ : β → Prop) [DecidablePred E₂]
    (hmap : ν₁.map f = ν₂)
    (hinv : ∀ a, ν₁ a ≠ 0 → (E₁ a ↔ E₂ (f a)))
    (hpos₁ : 0 < ∑' a, if E₁ a then (ν₁ a).toReal else 0)
    (hpos₂ : 0 < ∑' b, if E₂ b then (ν₂ b).toReal else 0) :
    (condPMF ν₁ E₁ hpos₁).map f = condPMF ν₂ E₂ hpos₂ := by
  classical
  have hpeq : ∑' a, (if E₁ a then (ν₁ a).toReal else 0) =
      ∑' b, (if E₂ b then (ν₂ b).toReal else 0) := by
    rw [← hmap, pmf_map_prob_eq]
    congr 1; funext a
    by_cases h0 : ν₁ a = 0
    · simp [h0]
    · simp [hinv a h0]
  ext b
  rw [PMF.map_apply]
  have htoR : ((∑' a, if b = f a then condPMF ν₁ E₁ hpos₁ a else 0)).toReal =
      (condPMF ν₂ E₂ hpos₂ b).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun a => by split_ifs; exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top)]
    rw [condPMF_toReal, ← hpeq]
    have hpull : (fun a => (if b = f a then condPMF ν₁ E₁ hpos₁ a else 0).toReal) =
        (fun a => (if b = f a ∧ E₂ (f a) then (ν₁ a).toReal else 0) /
          (∑' x, if E₁ x then (ν₁ x).toReal else 0)) := by
      funext a
      by_cases hb : b = f a
      · simp only [hb, true_and, ↓reduceIte, condPMF_toReal]
        by_cases h0 : ν₁ a = 0
        · simp [h0]
        · simp [hinv a h0]
      · simp [hb]
    rw [hpull, tsum_div_const]
    congr 1
    by_cases hE2 : E₂ b
    · simp only [hE2, ↓reduceIte, ← hmap, PMF.map_apply]
      rw [ENNReal.tsum_toReal_eq (fun a => by split_ifs; exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top)]
      congr 1; funext a
      by_cases hb : b = f a
      · subst hb; simp [hE2]
      · simp [hb]
    · simp only [hE2, ↓reduceIte]
      have hfn : (fun a => if b = f a ∧ E₂ (f a) then (ν₁ a).toReal else 0) = fun _ => 0 :=
        funext fun a => by
          by_cases hb : b = f a
          · subst hb; simp [hE2]
          · simp [hb]
      rw [hfn, tsum_zero]
  have hfin : ∑' a, (if b = f a then condPMF ν₁ E₁ hpos₁ a else 0) ≠ ⊤ := by
    have : ∑' a, (if b = f a then condPMF ν₁ E₁ hpos₁ a else 0) = ((condPMF ν₁ E₁ hpos₁).map f) b :=
      (PMF.map_apply _ _ _).symm
    rw [this]; exact PMF.apply_ne_top _ _
  exact (ENNReal.toReal_eq_toReal_iff' hfin (PMF.apply_ne_top _ _)).mp htoR

/-! ### 6. Full Limiting Properties of the Extracted Family `ν d` -/

/-- The bundled limiting family extracted from a sequence `(seq, l, u, F)` with `AvoidsList Ps (F k)`. -/
structure ExtractedLimit (Ps : List FinPoset) (L : ℕ) where
  seq : ℕ → ℕ
  l : ℕ → ℕ
  u : ℕ → ℕ
  w : ℕ → ℕ
  F : ∀ k, Finset (Finset (Fin (seq k)))
  μ : ∀ d k, PMF (FinSpace (DataI Ps L d) (DataK L d))
  φ : ℕ → ℕ
  ν : ∀ d, PMF (ExtSpace (DataI Ps L d) (DataK L d))
  pCyl : ∀ d, ExtSpace (DataI Ps L d) (DataK L d) → ℕ → ℝ
  hφ_mono : StrictMono φ
  hseq : Filter.Tendsto (fun k => seq (φ k)) Filter.atTop Filter.atTop
  hl : Filter.Tendsto (fun k => l (φ k)) Filter.atTop Filter.atTop
  hw_u : Filter.Tendsto (fun k => w (φ k) - u (φ k)) Filter.atTop Filter.atTop
  hseq_w : Filter.Tendsto (fun k => seq (φ k) - w (φ k)) Filter.atTop Filter.atTop
  hl_le_u : ∀ᶠ k in Filter.atTop, l (φ k) ≤ u (φ k)
  hFav : ∀ k, AvoidsList Ps (F k)
  hFrk : ∀ k, ∀ X ∈ F k, l k ≤ X.card ∧ X.card ≤ u k
  hμ_eq : ∀ d k (hd : d ≤ seq k) (hw : w k + d ≤ seq k),
    μ d k = samplePMF (Ps := Ps) (L := L) hd hw (F k)
  hlim : ∀ d ω M, Filter.Tendsto
    (fun k => ∑' x, if cylMatch M ω x then (μ d (φ k) x).toReal else 0)
    Filter.atTop (nhds (pCyl d ω M))
  hp_lim : ∀ d ω, Filter.Tendsto (fun M => pCyl d ω M) Filter.atTop (nhds (ν d ω).toReal)
  hp_le : ∀ d ω M, (ν d ω).toReal ≤ pCyl d ω M
  hp_anti : ∀ d ω M₁ M₂, M₁ ≤ M₂ → pCyl d ω M₂ ≤ pCyl d ω M₁

namespace ExtractedLimit

variable {Ps : List FinPoset} {L : ℕ} (E : ExtractedLimit Ps L)

lemma ev_valid (d : ℕ) :
    ∀ᶠ k in Filter.atTop,
      d ≤ E.seq (E.φ k) ∧ E.w (E.φ k) + d ≤ E.seq (E.φ k) ∧
      d + 1 ≤ E.l (E.φ k) ∧ E.l (E.φ k) ≤ E.u (E.φ k) ∧
      E.u (E.φ k) < E.w (E.φ k) := by
  filter_upwards [E.hseq.eventually_ge_atTop d,
    E.hseq_w.eventually_ge_atTop (d + 1),
    E.hl.eventually_ge_atTop (d + 1),
    E.hl_le_u,
    E.hw_u.eventually_ge_atTop 1] with k h1 h2 h3 h4 h5
  exact ⟨h1, by omega, h3, h4, by omega⟩

lemma face_consistent (d : ℕ) (bit : Bool) :
    (E.ν (d + 1)).map (projFace bit) = E.ν d := by
  refine pmf_map_eq_of_trunc_eq (E.ν (d + 1)) (E.ν d) (projFace bit) (fun M ω₀ hω₀ => ?_)
  rw [pmf_trunc_eq_pCyl (E.μ d) E.φ (E.ν d) (E.pCyl d) (E.hlim d) (E.hp_le d) M ω₀ hω₀]
  have ht1 := tendsto_prob_of_trunc (E.μ (d + 1)) E.φ (E.ν (d + 1)) (E.pCyl (d + 1))
    (E.hlim (d + 1)) (E.hp_le (d + 1)) M (fun ω => truncExt M (projFace bit ω) = ω₀)
    (fun ω => by simp [projFace_truncExt, truncExt_idempotent])
  have ht2 := E.hlim d ω₀ M
  have hev_eq : (fun k => ∑' x, if truncExt M (projFace bit (embedFin x)) = ω₀
      then (E.μ (d + 1) (E.φ k) x).toReal else 0) =ᶠ[Filter.atTop]
      (fun k => ∑' x, if cylMatch M ω₀ x then (E.μ d (E.φ k) x).toReal else 0) := by
    filter_upwards [E.ev_valid (d + 1)] with k ⟨hd, hw, hld, hlu, huw⟩
    have hd0 : d ≤ E.seq (E.φ k) := by omega
    have hw0 : E.w (E.φ k) + d ≤ E.seq (E.φ k) := by omega
    rw [E.hμ_eq (d + 1) (E.φ k) hd hw, E.hμ_eq d (E.φ k) hd0 hw0]
    have hL1 := samplePMF_expect (Ps := Ps) (L := L) hd hw (E.F (E.φ k))
      (fun x => if truncExt M (projFace bit (embedFin x)) = ω₀ then (1 : ℝ) else 0)
    have hL2 := samplePMF_expect (Ps := Ps) (L := L) hd0 hw0 (E.F (E.φ k))
      (fun x => if cylMatch M ω₀ x then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero] at hL1 hL2
    rw [hL1, hL2]; congr 1
    let ψ : Equiv.Perm (Fin (E.seq (E.φ k))) :=
      if bit then 1 else rotLast d (by omega)
    refine Finset.sum_bij (fun π _ => π * ψ) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_right_cancel h)
      (fun π _ => ⟨π * ψ⁻¹, Finset.mem_univ _, by simp⟩) (fun π _ => ?_)
    have hpf := projFace_sampleData (Ps := Ps) (L := L) hd hw (E.F (E.φ k))
      (fun A hA => (E.hFrk (E.φ k) A hA).1) (by omega) (by omega : d + 1 ≤ E.l (E.φ k)) bit π
    rw [hpf]
    by_cases hcm : cylMatch M ω₀ (sampleData (by omega : d ≤ E.seq (E.φ k))
        (by omega : E.w (E.φ k) + d ≤ E.seq (E.φ k)) (E.F (E.φ k)) (π * ψ))
    · have ht := (truncExt_embedFin_eq_iff M ω₀ hω₀ _).mpr hcm
      rw [show (if bit then π else π * rotLast d (by omega)) = π * ψ by cases bit <;> simp [ψ]]
      rw [if_pos ht, if_pos hcm]
    · have hnt : truncExt M (embedFin (sampleData (by omega : d ≤ E.seq (E.φ k))
          (by omega : E.w (E.φ k) + d ≤ E.seq (E.φ k)) (E.F (E.φ k))
          (if bit then π else π * rotLast d (by omega)))) ≠ ω₀ := fun he =>
        hcm (by
          rw [show (if bit then π else π * rotLast d (by omega)) = π * ψ by cases bit <;> simp [ψ]] at he
          exact (truncExt_embedFin_eq_iff M ω₀ hω₀ _).mp he)
      rw [if_neg hnt, if_neg hcm]
  exact tendsto_nhds_unique ht1 (ht2.congr' hev_eq.symm)

lemma perm_consistent (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    (E.ν d).map (projPerm σ) = E.ν d := by
  refine pmf_map_eq_of_trunc_eq (E.ν d) (E.ν d) (projPerm σ) (fun M ω₀ hω₀ => ?_)
  rw [pmf_trunc_eq_pCyl (E.μ d) E.φ (E.ν d) (E.pCyl d) (E.hlim d) (E.hp_le d) M ω₀ hω₀]
  have ht1 := tendsto_prob_of_trunc (E.μ d) E.φ (E.ν d) (E.pCyl d)
    (E.hlim d) (E.hp_le d) M (fun ω => truncExt M (projPerm σ ω) = ω₀)
    (fun ω => by simp [projPerm_truncExt, truncExt_idempotent])
  have ht2 := E.hlim d ω₀ M
  have hev_eq : (fun k => ∑' x, if truncExt M (projPerm σ (embedFin x)) = ω₀
      then (E.μ d (E.φ k) x).toReal else 0) =ᶠ[Filter.atTop]
      (fun k => ∑' x, if cylMatch M ω₀ x then (E.μ d (E.φ k) x).toReal else 0) := by
    filter_upwards [E.ev_valid d] with k ⟨hd, hw, _, _, _⟩
    rw [E.hμ_eq d (E.φ k) hd hw]
    have hL1 := samplePMF_expect (Ps := Ps) (L := L) hd hw (E.F (E.φ k))
      (fun x => if truncExt M (projPerm σ (embedFin x)) = ω₀ then (1 : ℝ) else 0)
    have hL2 := samplePMF_expect (Ps := Ps) (L := L) hd hw (E.F (E.φ k))
      (fun x => if cylMatch M ω₀ x then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero] at hL1 hL2
    rw [hL1, hL2]; congr 1
    refine Finset.sum_bij (fun π _ => π * embedPerm hd σ) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_right_cancel h)
      (fun π _ => ⟨π * (embedPerm hd σ)⁻¹, Finset.mem_univ _, by simp⟩) (fun π _ => ?_)
    rw [projPerm_sampleData hd hw (E.F (E.φ k)) σ π]
    by_cases hcm : cylMatch M ω₀ (sampleData hd hw (E.F (E.φ k)) (π * embedPerm hd σ))
    · rw [if_pos ((truncExt_embedFin_eq_iff M ω₀ hω₀ _).mpr hcm), if_pos hcm]
    · rw [if_neg (fun he => hcm ((truncExt_embedFin_eq_iff M ω₀ hω₀ _).mp he)), if_neg hcm]
  exact tendsto_nhds_unique ht1 (ht2.congr' hev_eq.symm)

lemma col_consistent (d : ℕ) (x : Finset (Fin d)) :
    (E.ν d).map (projCol x) = E.ν 0 :=
  projCol_map_eq E.ν E.face_consistent d x

lemma edge_consistent (d : ℕ) (x : Finset (Fin d)) (i : Fin d) (hi : i ∉ x) :
    (E.ν d).map (projEdge x i) = E.ν 1 :=
  projEdge_map_eq E.ν E.face_consistent E.perm_consistent d x i hi

/-- Helper: obtain a finite-sample permutation matching `ω` in the support of `ν d` up to radius `M`
with all asymptotic inequalities holding at index `φ k`. -/
lemma exists_perm_approx {d : ℕ} {ω : ExtSpace (DataI Ps L d) (DataK L d)}
    (hpos : E.ν d ω ≠ 0) (M : ℕ) :
    ∃ k : ℕ, ∃ hd : d ≤ E.seq (E.φ k), ∃ hw : E.w (E.φ k) + d ≤ E.seq (E.φ k),
      d + 1 ≤ E.l (E.φ k) ∧ E.l (E.φ k) ≤ E.u (E.φ k) ∧ E.u (E.φ k) < E.w (E.φ k) ∧
      M < E.w (E.φ k) - E.u (E.φ k) ∧
      ∃ π : Equiv.Perm (Fin (E.seq (E.φ k))),
        cylMatch M ω (sampleData hd hw (E.F (E.φ k)) π) := by
  have hp_pos : 0 < (E.ν d ω).toReal := ENNReal.toReal_pos hpos (PMF.apply_ne_top _ _)
  have hpc_pos : 0 < E.pCyl d ω M := lt_of_lt_of_le hp_pos (E.hp_le d ω M)
  obtain ⟨k, hk_pos, ⟨hd, hw, hld, hlu, huw⟩, hwuM⟩ :=
    (((E.hlim d ω M).eventually (Ioi_mem_nhds hpc_pos)).and
      ((E.ev_valid d).and (E.hw_u.eventually_ge_atTop (M + 1)))).exists
  rw [E.hμ_eq d (E.φ k) hd hw] at hk_pos
  have hex : ∃ x, samplePMF (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) x ≠ 0 ∧ cylMatch M ω x := by
    by_contra hnone; push Not at hnone
    have h0 : ∑' x, (if cylMatch M ω x
        then (samplePMF (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) x).toReal else 0) = 0 := by
      have hfn : (fun x => if cylMatch M ω x
          then (samplePMF (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) x).toReal else 0) = fun _ => 0 :=
        funext fun x => by
          by_cases hm : cylMatch M ω x
          · rw [if_pos hm, show samplePMF (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) x = 0 from
              by_contra fun hne => hnone x hne hm, ENNReal.toReal_zero]
          · simp [hm]
      rw [hfn, tsum_zero]
    linarith
  obtain ⟨x, hxne, hxm⟩ := hex
  obtain ⟨π, rfl⟩ := samplePMF_mem_support hd hw (E.F (E.φ k)) hxne
  exact ⟨k, hd, hw, hld, hlu, huw, by omega, π, hxm⟩

/-- Zero diagonal in the support of `ν d`. -/
lemma supp_diag {d : ℕ} {ω : ExtSpace (DataI Ps L d) (DataK L d)}
    (hpos : E.ν d ω ≠ 0) (a : Label Ps L × Finset (Fin d)) :
    ω.1 (a, a) = (0 : EInt) := by
  obtain ⟨k, hd, hw, _, _, _, _, π, hm⟩ := E.exists_perm_approx hpos 1
  have h1 := hm.1 (a, a)
  have h0 : (sampleData hd hw (E.F (E.φ k)) π).1 (a, a) = 0 := by
    simp [sampleData]
  cases h : ω.1 (a, a) using WithBot.recBotCoe with
  | bot => rw [h, h0] at h1; change (0 : ℤ) < -1 at h1; omega
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top => rw [h, h0] at h1; change (1 : ℤ) < 0 at h1; omega
    | coe z => rw [h, h0] at h1; change (0 : ℤ) = z at h1; rw [← h1]; rfl

/-- Antisymmetry for finite entries in the support of `ν d`. -/
lemma supp_antisym_fin {d : ℕ} {ω : ExtSpace (DataI Ps L d) (DataK L d)}
    (hpos : E.ν d ω ≠ 0) {a b : Label Ps L × Finset (Fin d)} {z : ℤ}
    (h : ω.1 (a, b) = (z : EInt)) :
    ω.1 (b, a) = ((-z : ℤ) : EInt) := by
  obtain ⟨k, hd, hw, _, _, _, _, π, hm⟩ := E.exists_perm_approx hpos (z.natAbs + 1)
  have h1 := hm.1 (a, b); rw [h] at h1; change _ = z at h1
  have h2 := hm.1 (b, a)
  have hneg : (sampleData hd hw (E.F (E.φ k)) π).1 (b, a) = -z := by
    dsimp [sampleData] at h1 ⊢; omega
  have hza : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
  cases hba : ω.1 (b, a) using WithBot.recBotCoe with
  | bot => rw [hba, hneg] at h2; change -z < -(z.natAbs + 1 : ℤ) at h2; omega
  | coe c =>
    cases c using WithTop.recTopCoe with
    | top => rw [hba, hneg] at h2; change (z.natAbs + 1 : ℤ) < -z at h2; omega
    | coe w => rw [hba, hneg] at h2; change -z = w at h2; rw [← h2]; rfl

lemma supp_antisym_bot {d : ℕ} {ω : ExtSpace (DataI Ps L d) (DataK L d)}
    (hpos : E.ν d ω ≠ 0) {a b : Label Ps L × Finset (Fin d)}
    (h : ω.1 (a, b) = ⊥) : ω.1 (b, a) = ⊤ := by
  obtain ⟨k, hd, hw, _, _, _, _, π, hm⟩ := E.exists_perm_approx hpos 1
  have h1 := hm.1 (a, b); rw [h] at h1; change _ < -(1 : ℤ) at h1
  have h2 := hm.1 (b, a)
  have hpos' : (1 : ℤ) < (sampleData hd hw (E.F (E.φ k)) π).1 (b, a) := by
    dsimp [sampleData] at h1 ⊢; omega
  cases hba : ω.1 (b, a) using WithBot.recBotCoe with
  | bot => rw [hba] at h2; change _ < -(1 : ℤ) at h2; omega
  | coe c =>
    cases c using WithTop.recTopCoe with
    | top => rfl
    | coe w =>
      -- Re-approximate with radius `w.natAbs + 1`!
      obtain ⟨k', hd', hw', _, _, _, _, π', hm'⟩ := E.exists_perm_approx hpos (w.natAbs + 1)
      have h1' := hm'.1 (a, b); rw [h] at h1'; change _ < -(w.natAbs + 1 : ℤ) at h1'
      have h2' := hm'.1 (b, a); rw [hba] at h2'; change _ = w at h2'
      have hwa : (w.natAbs : ℤ) = |w| := Int.natCast_natAbs w
      dsimp [sampleData] at h1' h2'; omega

lemma supp_antisym_top {d : ℕ} {ω : ExtSpace (DataI Ps L d) (DataK L d)}
    (hpos : E.ν d ω ≠ 0) {a b : Label Ps L × Finset (Fin d)}
    (h : ω.1 (a, b) = ⊤) : ω.1 (b, a) = ⊥ := by
  by_contra hne
  cases hba : ω.1 (b, a) using WithBot.recBotCoe with
  | bot => exact hne hba
  | coe c =>
    cases c using WithTop.recTopCoe with
    | top =>
      obtain ⟨k, hd, hw, _, _, _, _, π, hm⟩ := E.exists_perm_approx hpos 1
      have h1 := hm.1 (a, b); rw [h] at h1; change (1 : ℤ) < _ at h1
      have h2 := hm.1 (b, a); rw [hba] at h2; change (1 : ℤ) < _ at h2
      dsimp [sampleData] at h1 h2; omega
    | coe w =>
      have := E.supp_antisym_fin hpos hba
      rw [h] at this; exact (WithTop.top_ne_coe (WithBot.coe_injective this)).elim

/-- Triangle inequality for finite entries in the support of `ν d`. -/
lemma supp_add_fin {d : ℕ} {ω : ExtSpace (DataI Ps L d) (DataK L d)}
    (hpos : E.ν d ω ≠ 0) {a b c : Label Ps L × Finset (Fin d)} {z₁ z₂ : ℤ}
    (h1 : ω.1 (a, b) = (z₁ : EInt)) (h2 : ω.1 (b, c) = (z₂ : EInt)) :
    ω.1 (a, c) = ((z₁ + z₂ : ℤ) : EInt) := by
  let R : ℕ := z₁.natAbs + z₂.natAbs + 1
  obtain ⟨k, hd, hw, _, _, _, _, π, hm⟩ := E.exists_perm_approx hpos R
  have m1 := hm.1 (a, b); rw [h1] at m1; change _ = z₁ at m1
  have m2 := hm.1 (b, c); rw [h2] at m2; change _ = z₂ at m2
  have m3 := hm.1 (a, c)
  have hsum : (sampleData hd hw (E.F (E.φ k)) π).1 (a, c) = z₁ + z₂ := by
    dsimp [sampleData] at m1 m2 ⊢; omega
  have hR1 : (z₁.natAbs : ℤ) = |z₁| := Int.natCast_natAbs z₁
  have hR2 : (z₂.natAbs : ℤ) = |z₂| := Int.natCast_natAbs z₂
  cases hac : ω.1 (a, c) using WithBot.recBotCoe with
  | bot => rw [hac, hsum] at m3; change z₁ + z₂ < -(R : ℤ) at m3; omega
  | coe d' =>
    cases d' using WithTop.recTopCoe with
    | top => rw [hac, hsum] at m3; change (R : ℤ) < z₁ + z₂ at m3; omega
    | coe w => rw [hac, hsum] at m3; change z₁ + z₂ = w at m3; rw [← m3]; rfl

lemma supp_add_fin_bot {d : ℕ} {ω : ExtSpace (DataI Ps L d) (DataK L d)}
    (hpos : E.ν d ω ≠ 0) {a b c : Label Ps L × Finset (Fin d)} {z : ℤ}
    (h1 : ω.1 (a, b) = (z : EInt)) (h2 : ω.1 (b, c) = ⊥) : ω.1 (a, c) = ⊥ := by
  cases hac : ω.1 (a, c) using WithBot.recBotCoe with
  | bot => rfl
  | coe d' =>
    cases d' using WithTop.recTopCoe with
    | top =>
      obtain ⟨k, hd, hw, _, _, _, _, π, hm⟩ := E.exists_perm_approx hpos (z.natAbs + 1)
      have m1 := hm.1 (a, b); rw [h1] at m1; change _ = z at m1
      have m2 := hm.1 (b, c); rw [h2] at m2; change _ < -(z.natAbs + 1 : ℤ) at m2
      have m3 := hm.1 (a, c); rw [hac] at m3; change (z.natAbs + 1 : ℤ) < _ at m3
      have hza : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
      dsimp [sampleData] at m1 m2 m3; omega
    | coe w =>
      obtain ⟨k, hd, hw, _, _, _, _, π, hm⟩ := E.exists_perm_approx hpos (z.natAbs + w.natAbs + 1)
      have m1 := hm.1 (a, b); rw [h1] at m1; change _ = z at m1
      have m2 := hm.1 (b, c); rw [h2] at m2; change _ < -(z.natAbs + w.natAbs + 1 : ℤ) at m2
      have m3 := hm.1 (a, c); rw [hac] at m3; change _ = w at m3
      have hza : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
      have hwa : (w.natAbs : ℤ) = |w| := Int.natCast_natAbs w
      dsimp [sampleData] at m1 m2 m3; omega

lemma supp_add_fin_top {d : ℕ} {ω : ExtSpace (DataI Ps L d) (DataK L d)}
    (hpos : E.ν d ω ≠ 0) {a b c : Label Ps L × Finset (Fin d)} {z : ℤ}
    (h1 : ω.1 (a, b) = (z : EInt)) (h2 : ω.1 (b, c) = ⊤) : ω.1 (a, c) = ⊤ := by
  have h1' := E.supp_antisym_fin hpos h1
  have h2' := E.supp_antisym_top hpos h2
  have h3 := E.supp_antisym_bot hpos (by
    -- (c, a) = (c, b) + (b, a) = ⊥ + (-z)
    have hcb_bot : ω.1 (c, b) = ⊥ := h2'
    by_contra hne
    cases hca : ω.1 (c, a) using WithBot.recBotCoe with
    | bot => exact hne hca
    | coe d' =>
      cases d' using WithTop.recTopCoe with
      | top =>
        obtain ⟨k, hd, hw, _, _, _, _, π, hm⟩ := E.exists_perm_approx hpos (z.natAbs + 1)
        have m1 := hm.1 (b, a); rw [h1'] at m1; change _ = -z at m1
        have m2 := hm.1 (c, b); rw [hcb_bot] at m2; change _ < -(z.natAbs + 1 : ℤ) at m2
        have m3 := hm.1 (c, a); rw [hca] at m3; change (z.natAbs + 1 : ℤ) < _ at m3
        have hza : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
        dsimp [sampleData] at m1 m2 m3; omega
      | coe w =>
        obtain ⟨k, hd, hw, _, _, _, _, π, hm⟩ := E.exists_perm_approx hpos (z.natAbs + w.natAbs + 1)
        have m1 := hm.1 (b, a); rw [h1'] at m1; change _ = -z at m1
        have m2 := hm.1 (c, b); rw [hcb_bot] at m2; change _ < -(z.natAbs + w.natAbs + 1 : ℤ) at m2
        have m3 := hm.1 (c, a); rw [hca] at m3; change _ = w at m3
        have hza : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
        have hwa : (w.natAbs : ℤ) = |w| := Int.natCast_natAbs w
        dsimp [sampleData] at m1 m2 m3; omega)
  exact h3

/-- Horizontal monotonicity in the support of `ν d`: `x ⊆ y → ω.1 ((Q, x), (Q, y)) ≥ 0`. -/
lemma supp_anti_horiz {d : ℕ} {ω : ExtSpace (DataI Ps L d) (DataK L d)}
    (hpos : E.ν d ω ≠ 0) (Q : Label Ps L) {x y : Finset (Fin d)} (hxy : x ⊆ y) :
    (0 : EInt) ≤ ω.1 ((Q, x), (Q, y)) := by
  obtain ⟨k, hd, hw, _, _, _, _, π, hm⟩ := E.exists_perm_approx hpos 1
  have h1 := hm.1 ((Q, x), (Q, y))
  have hnn : 0 ≤ (sampleData hd hw (E.F (E.φ k)) π).1 ((Q, x), (Q, y)) := by
    dsimp [sampleData]
    have := occTime_anti_horiz hd hw (E.F (E.φ k)) π Q hxy
    omega
  cases h : ω.1 ((Q, x), (Q, y)) using WithBot.recBotCoe with
  | bot => rw [h] at h1; change _ < -(1 : ℤ) at h1; omega
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top => exact le_top
    | coe z =>
      rw [h] at h1; change _ = z at h1
      have hz : 0 ≤ z := by omega
      exact (eint_coe_le_coe_iff 0 z).mpr hz

/-- Dummy is strictly above every flagged chain label in the support of `ν d`. -/
lemma supp_dummy_above_hit {d : ℕ} {ω : ExtSpace (DataI Ps L d) (DataK L d)}
    (hpos : E.ν d ω ≠ 0) (c : Fin L) (x : Finset (Fin d))
    (hflag : ω.2 (c, x) = true) :
    ω.1 ((.dummy, x), (.chain c, x)) = ⊤ := by
  by_contra hne
  cases h : ω.1 ((.dummy, x), (.chain c, x)) using WithBot.recBotCoe with
  | bot =>
    obtain ⟨k, hd, hw, _, _, _, _, π, hm⟩ := E.exists_perm_approx hpos 1
    have h1 := hm.1 ((.dummy, x), (.chain c, x)); rw [h] at h1; change _ < -(1 : ℤ) at h1
    have hle := occTime_le_cutoff (Ps := Ps) hd hw (E.F (E.φ k)) π (.chain c) x
    have hdu := occTime_dummy (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) π x (by
      have hxc := x.card_le_univ; simp only [Fintype.card_fin] at hxc; omega)
    dsimp [sampleData] at h1; omega
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top => exact hne h
    | coe z =>
      obtain ⟨k, hd, hw, _, _, _, hwu, π, hm⟩ := E.exists_perm_approx hpos (z.natAbs + 1)
      have h1 := hm.1 ((.dummy, x), (.chain c, x)); rw [h] at h1; change _ = z at h1
      have h2 := congrFun hm.2 (c, x); rw [hflag] at h2
      have hmem : colSet hd π x (occTime (Ps := Ps) hd hw (E.F (E.φ k)) π (.chain c) x) ∈ E.F (E.φ k) := by
        dsimp [sampleData] at h2; simpa using h2.symm
      have hcr : (colSet hd π x (occTime (Ps := Ps) hd hw (E.F (E.φ k)) π (.chain c) x)).card ≤ E.u (E.φ k) :=
        (E.hFrk (E.φ k) _ hmem).2
      have ht_le : occTime (Ps := Ps) hd hw (E.F (E.φ k)) π (.chain c) x ≤ E.seq (E.φ k) - d :=
        (occTime_le_cutoff hd hw (E.F (E.φ k)) π (.chain c) x).trans (by omega)
      rw [card_colSet hd π x ht_le] at hcr
      have hdu := occTime_dummy (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) π x (by
        have hxc := x.card_le_univ; simp only [Fintype.card_fin] at hxc; omega)
      have hza : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
      dsimp [sampleData] at h1; omega

/-- Finite drop bound in `d = 1`: `ν 1 {H_Q(0) - H_Q(1) = +∞} = 0`. -/
lemma drop_one_ne_top (Q : Label Ps L) :
    ∑' ω, (if ω.1 ((Q, ∅), (Q, {0})) = ⊤ then (E.ν 1 ω).toReal else 0) = 0 := by
  have hnonneg : 0 ≤ ∑' ω, (if ω.1 ((Q, ∅), (Q, {0})) = ⊤ then (E.ν 1 ω).toReal else 0) :=
    tsum_nonneg (fun _ => by split_ifs <;> positivity)
  have hsumm_ν : Summable (fun ω => (E.ν 1 ω).toReal) :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  refine le_antisymm ?_ hnonneg
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  rw [zero_add]
  obtain ⟨R, hR⟩ := exists_nat_one_div_lt hε
  let Ev (ω : ExtSpace (DataI Ps L 1) (DataK L 1)) : Prop :=
    ((R : ℤ) : EInt) < ω.1 ((Q, ∅), (Q, {0}))
  have hEv_tr : ∀ ω, Ev (truncExt R ω) ↔ Ev ω := by
    intro ω; dsimp only [Ev, truncExt]
    cases h : ω.1 ((Q, ∅), (Q, {0})) using WithBot.recBotCoe with
    | bot => simp [truncEInt]
    | coe b =>
      cases b using WithTop.recTopCoe with
      | top => simp [truncEInt]
      | coe k =>
        dsimp only [truncEInt]
        split_ifs with h1 h2
        · constructor
          · intro hc; exact (not_lt_of_ge bot_le hc).elim
          · intro hc
            have : (R : ℤ) < k := (eint_coe_lt_coe_iff _ _).mp hc
            omega
        · simp only [show ((R : ℤ) : EInt) < ⊤ from WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _), true_iff]
          exact (eint_coe_lt_coe_iff _ _).mpr h2
        · rfl
  have ht := tendsto_prob_of_trunc (E.μ 1) E.φ (E.ν 1) (E.pCyl 1) (E.hlim 1) (E.hp_le 1) R Ev hEv_tr
  have hle_R : ∀ᶠ k in Filter.atTop,
      ∑' x, (if Ev (embedFin x) then (E.μ 1 (E.φ k) x).toReal else 0) ≤
      1 / ((R + 1 : ℕ) : ℝ) := by
    filter_upwards [E.ev_valid 1] with k ⟨hd, hw, hld, hlu, huw⟩
    rw [E.hμ_eq 1 (E.φ k) hd hw]
    have hL := samplePMF_expect (Ps := Ps) (L := L) hd hw (E.F (E.φ k))
      (fun x => if Ev (embedFin x) then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero] at hL
    rw [hL]
    have hins := insertion_drop_event_le (Ps := Ps) (L := L) (n := E.seq (E.φ k)) (w := E.w (E.φ k))
      hd hw (by omega) (E.F (E.φ k)) (fun A hA => (by have := (E.hFrk (E.φ k) A hA).1; omega))
      Q (fun _ => True) (fun _ => True) (fun _ _ _ _ _ => trivial)
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      smul_eq_mul, mul_one] at hins
    have hmarkov : (R + 1 : ℕ) *
        ∑ π : Equiv.Perm (Fin (E.seq (E.φ k))),
          (if Ev (embedFin (sampleData hd hw (E.F (E.φ k)) π)) then (1 : ℕ) else 0) ≤
        (E.seq (E.φ k)).factorial := by
      calc (R + 1 : ℕ) *
            ∑ π : Equiv.Perm (Fin (E.seq (E.φ k))),
              (if Ev (embedFin (sampleData hd hw (E.F (E.φ k)) π)) then (1 : ℕ) else 0)
          = ∑ π : Equiv.Perm (Fin (E.seq (E.φ k))),
              (if Ev (embedFin (sampleData hd hw (E.F (E.φ k)) π)) then R + 1 else 0) := by
              rw [Finset.mul_sum]; congr 1; funext π; split_ifs <;> simp
        _ ≤ ∑ π : Equiv.Perm (Fin (E.seq (E.φ k))),
              (occTime hd hw (E.F (E.φ k)) π Q ∅ - occTime hd hw (E.F (E.φ k)) π Q {⟨0, by omega⟩}) := by
              refine Finset.sum_le_sum (fun π _ => ?_)
              split_ifs with hev
              · dsimp [Ev, embedFin, sampleData] at hev
                have hgt : (R : ℤ) <
                    (occTime hd hw (E.F (E.φ k)) π Q ∅ : ℤ) -
                    (occTime hd hw (E.F (E.φ k)) π Q {⟨0, by omega⟩} : ℤ) :=
                  (eint_coe_lt_coe_iff _ _).mp hev
                omega
              · exact Nat.zero_le _
        _ ≤ (E.seq (E.φ k)).factorial := hins
    have hfac_pos : (0 : ℝ) < (E.seq (E.φ k)).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hRp_pos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
    have hmarkov_r : ((R + 1 : ℕ) : ℝ) *
        ∑ π : Equiv.Perm (Fin (E.seq (E.φ k))),
          (if Ev (embedFin (sampleData hd hw (E.F (E.φ k)) π)) then (1 : ℝ) else 0) ≤
        ((E.seq (E.φ k)).factorial : ℝ) := by
      exact_mod_cast hmarkov
    rw [div_le_div_iff₀ hfac_pos hRp_pos]
    linarith
  have htop_le : ∑' ω, (if ω.1 ((Q, ∅), (Q, {0})) = ⊤ then (E.ν 1 ω).toReal else 0) ≤
      ∑' ω, (if Ev ω then (E.ν 1 ω).toReal else 0) :=
    (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun ω => by by_cases h : ω.1 ((Q, ∅), (Q, {0})) = ⊤ <;> simp [h, ENNReal.toReal_nonneg]) hsumm_ν).tsum_le_tsum
      (fun ω => by
        by_cases h : ω.1 ((Q, ∅), (Q, {0})) = ⊤
        · have hev : Ev ω := by dsimp [Ev]; rw [h]; exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
          rw [if_pos h, if_pos hev]
        · rw [if_neg h]; split_ifs <;> positivity)
      (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun ω => by by_cases h : Ev ω <;> simp [h, ENNReal.toReal_nonneg]) hsumm_ν)
  have hlim_le := le_of_tendsto ht hle_R
  push_cast at hlim_le
  linarith [htop_le, hlim_le, hR]

/-- In the support of `ν d`, every single-edge drop `(Q, x) → (Q, insert i x)` is a nonnegative finite integer. -/
lemma supp_edge_drop_fin_nonneg {d : ℕ} {ω : ExtSpace (DataI Ps L d) (DataK L d)}
    (hpos : E.ν d ω ≠ 0) (Q : Label Ps L) (x : Finset (Fin d)) (i : Fin d) (hi : i ∉ x) :
    ∃ k : ℕ, ω.1 ((Q, x), (Q, insert i x)) = ((k : ℤ) : EInt) := by
  have hnot_top : ω.1 ((Q, x), (Q, insert i x)) ≠ ⊤ := by
    intro htop
    have h1 := E.edge_consistent d x i hi
    have hprob0 : ∑' ω₁, (if ω₁.1 ((Q, ∅), (Q, {0})) = ⊤ then (E.ν 1 ω₁).toReal else 0) = 0 :=
      E.drop_one_ne_top Q
    rw [← h1, pmf_map_prob_eq] at hprob0
    have hsumm : Summable (fun ω' => if (projEdge x i ω').1 ((Q, ∅), (Q, {0})) = ⊤
        then (E.ν d ω').toReal else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs; exact le_rfl; exact ENNReal.toReal_nonneg)
        (ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top))
    have hle := hsumm.le_tsum ω (fun _ _ => by split_ifs <;> positivity)
    rw [hprob0] at hle
    have hpe : (projEdge x i ω).1 ((Q, ∅), (Q, {0})) = ⊤ := by
      simp only [projEdge, Finset.notMem_empty, ↓reduceIte,
        show (⟨0, by have := i.isLt; omega⟩ : Fin 1) ∈ ({0} : Finset (Fin 1)) from Finset.mem_singleton_self _]
      exact htop
    simp only [hpe, ↓reduceIte] at hle
    have : 0 < (E.ν d ω).toReal := ENNReal.toReal_pos hpos (PMF.apply_ne_top _ _)
    linarith
  have hge := E.supp_anti_horiz hpos Q (Finset.subset_insert i x)
  cases h : ω.1 ((Q, x), (Q, insert i x)) using WithBot.recBotCoe with
  | bot =>
    rw [h] at hge
    exact (not_le_of_gt (WithBot.bot_lt_coe ((0 : ℤ) : WithTop ℤ)) hge).elim
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top => exact (hnot_top h).elim
    | coe z =>
      rw [h] at hge
      have hz : 0 ≤ z := (eint_coe_le_coe_iff _ _).mp hge
      exact ⟨z.toNat, congrArg (fun a : ℤ => (a : EInt)) (Int.toNat_of_nonneg hz).symm⟩

/-- In the support of `ν d`, `H_Q(∅) - H_Q(x)` is a nonnegative finite integer for every `Q, x`. -/
lemma supp_same_label_fin_nonneg {d : ℕ} {ω : ExtSpace (DataI Ps L d) (DataK L d)}
    (hpos : E.ν d ω ≠ 0) (Q : Label Ps L) (x : Finset (Fin d)) :
    ∃ k : ℕ, ω.1 ((Q, ∅), (Q, x)) = ((k : ℤ) : EInt) := by
  induction x using Finset.induction_on with
  | empty => exact ⟨0, E.supp_diag hpos (Q, ∅)⟩
  | @insert i x hi ih =>
    obtain ⟨k1, hk1⟩ := ih
    obtain ⟨k2, hk2⟩ := E.supp_edge_drop_fin_nonneg hpos Q x i hi
    exact ⟨k1 + k2, by
      have := E.supp_add_fin hpos hk1 hk2
      simpa [Nat.cast_add] using this⟩

/-- In the support of `ν d`, `eintRel` of `(Q₁, x) - (Q₂, x)` equals `eintRel` at column `∅`. -/
lemma supp_tau_col_eq {d : ℕ} {ω : ExtSpace (DataI Ps L d) (DataK L d)}
    (hpos : E.ν d ω ≠ 0) (Q₁ Q₂ : Label Ps L) (x : Finset (Fin d)) :
    eintRel (ω.1 ((Q₁, x), (Q₂, x))) = tauOf ω (Q₁, Q₂) := by
  obtain ⟨k1, hk1⟩ := E.supp_same_label_fin_nonneg hpos Q₁ x
  obtain ⟨k2, hk2⟩ := E.supp_same_label_fin_nonneg hpos Q₂ x
  have hk1_neg := E.supp_antisym_fin hpos hk1
  dsimp only [tauOf]
  cases h : ω.1 ((Q₁, ∅), (Q₂, ∅)) using WithBot.recBotCoe with
  | bot =>
    have h1 := E.supp_add_fin_bot hpos hk1_neg h
    have h2 : ω.1 ((Q₁, x), (Q₂, x)) = ⊥ := by
      have h1' := E.supp_antisym_bot hpos h1
      have h3 := E.supp_add_fin_top hpos (E.supp_antisym_fin hpos hk2) h1'
      exact E.supp_antisym_top hpos h3
    rw [h2]
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top =>
      have h1 := E.supp_add_fin_top hpos hk1_neg h
      have h2 : ω.1 ((Q₁, x), (Q₂, x)) = ⊤ := by
        have h1' := E.supp_antisym_top hpos h1
        have h3 := E.supp_add_fin_bot hpos (E.supp_antisym_fin hpos hk2) h1'
        exact E.supp_antisym_bot hpos h3
      rw [h2]
      exact rfl
    | coe z =>
      have h1 := E.supp_add_fin hpos hk1_neg h
      have h2 := E.supp_add_fin hpos h1 hk2
      rw [h2]; rfl

lemma supp_tau_face_eq {d : ℕ} {ω : ExtSpace (DataI Ps L (d + 1)) (DataK L (d + 1))}
    (hpos : E.ν (d + 1) ω ≠ 0) (bit : Bool) :
    tauOf (projFace bit ω) = tauOf ω := by
  funext ⟨Q₁, Q₂⟩
  cases bit <;> exact E.supp_tau_col_eq hpos Q₁ Q₂ _

lemma supp_tau_perm_eq {d : ℕ} {ω : ExtSpace (DataI Ps L d) (DataK L d)}
    (σ : Equiv.Perm (Fin d)) :
    tauOf (projPerm σ ω) = tauOf ω := by
  funext ⟨Q₁, Q₂⟩
  simp [tauOf, projPerm]

/-- Probability of `{tauOf ω = ρ}` is independent of dimension `d`. -/
lemma tau_prob_eq (d : ℕ) (ρ : TauType Ps L) :
    ∑' ω, (if tauOf ω = ρ then (E.ν d ω).toReal else 0) =
    ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal else 0) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← ih, ← E.face_consistent d false, pmf_map_prob_eq]
    refine tsum_congr (fun ω => ?_)
    by_cases h0 : E.ν (d + 1) ω = 0
    · simp [h0]
    · simp [E.supp_tau_face_eq h0 false]

/-- Conditional limiting law `(ν d | tauOf = ρ)`. -/
noncomputable def condNu (ρ : TauType Ps L)
    (hρ : 0 < ∑' ω, if tauOf ω = ρ then (E.ν 0 ω).toReal else 0) (d : ℕ) :
    PMF (ExtSpace (DataI Ps L d) (DataK L d)) :=
  condPMF (E.ν d) (fun ω => tauOf ω = ρ) (by rw [E.tau_prob_eq d ρ]; exact hρ)

lemma condNu_face_consistent (ρ : TauType Ps L)
    (hρ : 0 < ∑' ω, if tauOf ω = ρ then (E.ν 0 ω).toReal else 0)
    (d : ℕ) (bit : Bool) :
    (E.condNu ρ hρ (d + 1)).map (projFace bit) = E.condNu ρ hρ d :=
  condPMF_map_eq (E.ν (d + 1)) (E.ν d) (projFace bit) _ _
    (E.face_consistent d bit)
    (fun _ h0 => by rw [E.supp_tau_face_eq h0 bit])
    _ _

lemma condNu_perm_consistent (ρ : TauType Ps L)
    (hρ : 0 < ∑' ω, if tauOf ω = ρ then (E.ν 0 ω).toReal else 0)
    (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    (E.condNu ρ hρ d).map (projPerm σ) = E.condNu ρ hρ d :=
  condPMF_map_eq (E.ν d) (E.ν d) (projPerm σ) _ _
    (E.perm_consistent d σ)
    (fun ω _ => by rw [ExtractedLimit.supp_tau_perm_eq σ])
    _ _

lemma condNu_col_consistent (ρ : TauType Ps L)
    (hρ : 0 < ∑' ω, if tauOf ω = ρ then (E.ν 0 ω).toReal else 0)
    (d : ℕ) (x : Finset (Fin d)) :
    (E.condNu ρ hρ d).map (projCol x) = E.condNu ρ hρ 0 :=
  projCol_map_eq (E.condNu ρ hρ) (E.condNu_face_consistent ρ hρ) d x

lemma condNu_edge_consistent (ρ : TauType Ps L)
    (hρ : 0 < ∑' ω, if tauOf ω = ρ then (E.ν 0 ω).toReal else 0)
    (d : ℕ) (x : Finset (Fin d)) (i : Fin d) (hi : i ∉ x) :
    (E.condNu ρ hρ d).map (projEdge x i) = E.condNu ρ hρ 1 :=
  projEdge_map_eq (E.condNu ρ hρ) (E.condNu_face_consistent ρ hρ)
    (E.condNu_perm_consistent ρ hρ) d x i hi

/-- **Equation (3): Conditional expected drop bound (finite-sum form)** —
every finite partial sum of `(H_Q(0) - H_Q(1)) * 1_{τ = ρ}` is at most `ν 0 {τ = ρ}`.
Implies both `Summable` and the `tsum` inequality `cond_drop_bound`. -/
theorem cond_drop_bound_sum_le (ρ : TauType Ps L) (Q : Label Ps L)
    (S : Finset (ExtSpace (DataI Ps L 1) (DataK L 1))) :
    ∑ ω ∈ S, (if tauOf ω = ρ then (E.ν 1 ω).toReal * (eintToInt (ω.1 ((Q, ∅), (Q, {0}))) : ℝ) else 0)
    ≤ ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal else 0) := by
  classical
  let pρ : ℝ := ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal else 0)
  have hsumm₁ : Summable (fun ω => (E.ν 1 ω).toReal) :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hsumm₀ : Summable (fun ω => (E.ν 0 ω).toReal) :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  -- Nonnegativity of every term in the LHS sum (since drops are ≥ 0 a.s.).
  have hterm_nn : ∀ ω, 0 ≤ (if tauOf ω = ρ
      then (E.ν 1 ω).toReal * (eintToInt (ω.1 ((Q, ∅), (Q, {0}))) : ℝ) else 0) := by
    intro ω; by_cases h0 : E.ν 1 ω = 0
    · simp [h0]
    · by_cases hτ : tauOf ω = ρ
      · simp only [hτ, ↓reduceIte]
        obtain ⟨k, hk⟩ := E.supp_edge_drop_fin_nonneg h0 Q ∅ 0 (Finset.notMem_empty _)
        have : ({0} : Finset (Fin 1)) = insert 0 ∅ := rfl
        rw [this, hk]; dsimp only [eintToInt]
        exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg k)
      · simp [hτ]
  -- Truncated events `E₁(B, M)` in `d = 1` and `E₀(B, M)` in `d = 0`.
  let E1 (B M : ℕ) (ω : ExtSpace (DataI Ps L 1) (DataK L 1)) : Prop :=
    (∀ Q' : Label Ps L,
      (0 : EInt) ≤ ω.1 ((Q', ∅), (Q', {0})) ∧ ω.1 ((Q', ∅), (Q', {0})) ≤ ((B : ℤ) : EInt)) ∧
    (∀ Q₁ Q₂ : Label Ps L,
      match ρ (Q₁, Q₂) with
      | none => ∃ z : ℤ, |z| ≤ (B : ℤ) ∧ ω.1 ((Q₁, {0}), (Q₂, {0})) = (z : EInt)
      | some false => ω.1 ((Q₁, {0}), (Q₂, {0})) < (( -(M : ℤ) : ℤ) : WithTop ℤ)
      | some true => ((M : ℤ) : EInt) < ω.1 ((Q₁, {0}), (Q₂, {0})))
  let E0 (B M : ℕ) (ω : ExtSpace (DataI Ps L 0) (DataK L 0)) : Prop :=
    ∀ Q₁ Q₂ : Label Ps L,
      match ρ (Q₁, Q₂) with
      | none => ∃ z : ℤ, |z| ≤ ((2 * B + 1 : ℕ) : ℤ) ∧ ω.1 ((Q₁, ∅), (Q₂, ∅)) = (z : EInt)
      | some false => ω.1 ((Q₁, ∅), (Q₂, ∅)) < ((-((M - B - 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ)
      | some true => (((M - B - 1 : ℕ) : ℤ) : EInt) < ω.1 ((Q₁, ∅), (Q₂, ∅))
  -- Factorization through `truncExt M` whenever `2 * B + 1 ≤ M`.
  have htr_iff : ∀ (M : ℕ) (a : EInt) (k : ℤ), |k| ≤ (M : ℤ) →
      (truncEInt M a = (k : EInt) ↔ a = (k : EInt)) := by
    intro M a k hk
    rw [abs_le] at hk
    cases a using WithBot.recBotCoe with
    | bot => simp [truncEInt]
    | coe b =>
      cases b using WithTop.recTopCoe with
      | top => simp [truncEInt]
      | coe z =>
        dsimp only [truncEInt]
        split_ifs with h1 h2
        · constructor
          · intro hc; exact (WithBot.bot_ne_coe hc).elim
          · intro hc; have := eint_coe_injective hc; omega
        · constructor
          · intro hc; exact (WithTop.top_ne_coe (WithBot.coe_injective hc)).elim
          · intro hc; have := eint_coe_injective hc; omega
        · rfl
  have htr_lt : ∀ (M : ℕ) (a : EInt) (c : ℕ), c ≤ M →
      (truncEInt M a < ((-(c : ℤ) : ℤ) : WithTop ℤ) ↔ a < ((-(c : ℤ) : ℤ) : WithTop ℤ)) := by
    intro M a c hc
    cases a using WithBot.recBotCoe with
    | bot => simp [truncEInt]
    | coe b =>
      cases b using WithTop.recTopCoe with
      | top => simp [truncEInt]
      | coe z =>
        dsimp only [truncEInt]
        split_ifs with h1 h2
        · simp only [show (⊥ : EInt) < ((-(c : ℤ) : ℤ) : WithTop ℤ) from WithBot.bot_lt_coe _, true_iff]
          exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (by omega))
        · simp only [show ¬ ((⊤ : EInt) < ((-(c : ℤ) : ℤ) : WithTop ℤ)) from not_lt_of_ge le_top, false_iff]
          intro hlt; have : z < -(c : ℤ) := WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hlt); omega
        · rfl
  have htr_gt : ∀ (M : ℕ) (a : EInt) (c : ℕ), c ≤ M →
      (((c : ℤ) : EInt) < truncEInt M a ↔ ((c : ℤ) : EInt) < a) := by
    intro M a c hc
    cases a using WithBot.recBotCoe with
    | bot => simp [truncEInt]
    | coe b =>
      cases b using WithTop.recTopCoe with
      | top => simp [truncEInt]
      | coe z =>
        dsimp only [truncEInt]
        split_ifs with h1 h2
        · simp only [show ¬ (((c : ℤ) : EInt) < ⊥) from not_lt_of_ge bot_le, false_iff]
          intro hlt; have : (c : ℤ) < z := WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hlt); omega
        · simp only [show ((c : ℤ) : EInt) < ⊤ from WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _), true_iff]
          exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (by omega))
        · rfl
  -- Step A: For every `B ≥ 1` and `M ≥ 2 * B + 1`, apply `insertion_drop_event_le` + Portmanteau!
  have hBM_bound : ∀ (B M : ℕ), 1 ≤ B → 2 * B + 1 ≤ M →
      ∑' ω, (if E1 B M ω then (E.ν 1 ω).toReal * (eintToInt (ω.1 ((Q, ∅), (Q, {0}))) : ℝ) else 0) ≤
      ∑' ω, (if E0 B M ω then (E.ν 0 ω).toReal else 0) := by
    intro B M hB hM
    let g (ω : ExtSpace (DataI Ps L 1) (DataK L 1)) : ℝ :=
      if E1 B M ω then (eintToInt (ω.1 ((Q, ∅), (Q, {0}))) : ℝ) else 0
    have hE1_tr : ∀ ω, E1 B M (truncExt M ω) ↔ E1 B M ω := by
      intro ω; dsimp only [E1, truncExt]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun Q' => ?_, fun Q₁ Q₂ => ?_⟩
        · obtain ⟨ha, hb⟩ := h1 Q'
          constructor
          · by_contra hlt; push Not at hlt
            have := (htr_lt M _ 0 (Nat.zero_le M)).mpr (by simpa using hlt)
            exact not_lt_of_ge ha (by simpa using this)
          · by_contra hgt; push Not at hgt
            have := (htr_gt M _ B (by omega)).mpr hgt
            exact not_lt_of_ge hb this
        · have h12 := h2 Q₁ Q₂
          cases hρ : ρ (Q₁, Q₂) with
          | none =>
            rw [hρ] at h12; obtain ⟨z, hz, hze⟩ := h12
            exact ⟨z, hz, (htr_iff M _ z (hz.trans (by omega))).mp hze⟩
          | some b =>
            cases b
            · rw [hρ] at h12; exact (htr_lt M _ M le_rfl).mp h12
            · rw [hρ] at h12; exact (htr_gt M _ M le_rfl).mp h12
      · rintro ⟨h1, h2⟩
        refine ⟨fun Q' => ?_, fun Q₁ Q₂ => ?_⟩
        · obtain ⟨ha, hb⟩ := h1 Q'
          constructor
          · by_contra hlt; push Not at hlt
            have := (htr_lt M _ 0 (Nat.zero_le M)).mp (by simpa using hlt)
            exact not_lt_of_ge ha (by simpa using this)
          · by_contra hgt; push Not at hgt
            have := (htr_gt M _ B (by omega)).mp hgt
            exact not_lt_of_ge hb this
        · have h12 := h2 Q₁ Q₂
          cases hρ : ρ (Q₁, Q₂) with
          | none =>
            rw [hρ] at h12; obtain ⟨z, hz, hze⟩ := h12
            exact ⟨z, hz, (htr_iff M _ z (hz.trans (by omega))).mpr hze⟩
          | some b =>
            cases b
            · rw [hρ] at h12; exact (htr_lt M _ M le_rfl).mpr h12
            · rw [hρ] at h12; exact (htr_gt M _ M le_rfl).mpr h12
    have hE0_tr : ∀ ω, E0 B M (truncExt M ω) ↔ E0 B M ω := by
      intro ω; dsimp only [E0, truncExt]
      constructor
      · intro h Q₁ Q₂; have h12 := h Q₁ Q₂
        cases hρ : ρ (Q₁, Q₂) with
        | none =>
          rw [hρ] at h12; obtain ⟨z, hz, hze⟩ := h12
          exact ⟨z, hz, (htr_iff M _ z (hz.trans (by omega))).mp hze⟩
        | some b =>
          cases b
          · rw [hρ] at h12; exact (htr_lt M _ (M - B - 1) (by omega)).mp h12
          · rw [hρ] at h12; exact (htr_gt M _ (M - B - 1) (by omega)).mp h12
      · intro h Q₁ Q₂; have h12 := h Q₁ Q₂
        cases hρ : ρ (Q₁, Q₂) with
        | none =>
          rw [hρ] at h12; obtain ⟨z, hz, hze⟩ := h12
          exact ⟨z, hz, (htr_iff M _ z (hz.trans (by omega))).mpr hze⟩
        | some b =>
          cases b
          · rw [hρ] at h12; exact (htr_lt M _ (M - B - 1) (by omega)).mpr h12
          · rw [hρ] at h12; exact (htr_gt M _ (M - B - 1) (by omega)).mpr h12
    have hg_tr : ∀ ω, g (truncExt M ω) = g ω := by
      intro ω; dsimp only [g]
      by_cases h1 : E1 B M ω
      · simp only [h1, (hE1_tr ω).mpr h1, ↓reduceIte]
        have ⟨ha, hb⟩ := h1.1 Q
        cases hv : ω.1 ((Q, ∅), (Q, {0})) using WithBot.recBotCoe with
        | bot => rw [hv] at ha; exact (not_le_of_gt (WithBot.bot_lt_coe _) ha).elim
        | coe b =>
          cases b using WithTop.recTopCoe with
          | top => rw [hv] at hb; exact (not_le_of_gt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)) hb).elim
          | coe z =>
            rw [hv] at ha hb
            have h0 : 0 ≤ z := (eint_coe_le_coe_iff _ _).mp ha
            have hBz : z ≤ (B : ℤ) := (eint_coe_le_coe_iff _ _).mp hb
            have : truncEInt M (z : EInt) = (z : EInt) := by
              change (if z < -(M : ℤ) then (⊥ : EInt) else if (M : ℤ) < z then ⊤ else (z : EInt)) = (z : EInt)
              rw [ite_eq_right (by omega : ¬ z < -(M : ℤ)), ite_eq_right (by omega : ¬ (M : ℤ) < z)]
            dsimp only [truncExt]; rw [hv]
            exact congrArg (fun a => (eintToInt a : ℝ)) this
      · simp [h1, show ¬ E1 B M (truncExt M ω) from fun h => h1 ((hE1_tr ω).mp h)]
    have ht1 := tendsto_expect_of_trunc (E.μ 1) E.φ (E.ν 1) (E.pCyl 1) (E.hlim 1) (E.hp_le 1) M g hg_tr
    have ht2 := tendsto_prob_of_trunc (E.μ 0) E.φ (E.ν 0) (E.pCyl 0) (E.hlim 0) (E.hp_le 0) M (E0 B M) hE0_tr
    have hfin : ∀ᶠ k in Filter.atTop,
        ∑' x, (E.μ 1 (E.φ k) x).toReal * g (embedFin x) ≤
        ∑' x, (if E0 B M (embedFin x) then (E.μ 0 (E.φ k) x).toReal else 0) := by
      filter_upwards [E.ev_valid 1] with k ⟨hd, hw, hld, hlu, huw⟩
      have hd0 : 0 ≤ E.seq (E.φ k) := Nat.zero_le _
      have hw0 : E.w (E.φ k) + 0 ≤ E.seq (E.φ k) := by omega
      rw [E.hμ_eq 1 (E.φ k) hd hw, E.hμ_eq 0 (E.φ k) hd0 hw0]
      rw [samplePMF_expect]
      have hL2 := samplePMF_expect (Ps := Ps) (L := L) hd0 hw0 (E.F (E.φ k))
        (fun x => if E0 B M (embedFin x) then (1 : ℝ) else 0)
      simp only [mul_ite, mul_one, mul_zero] at hL2
      rw [hL2]
      have hins := insertion_drop_event_le (Ps := Ps) (L := L)
        (n := E.seq (E.φ k)) (w := E.w (E.φ k)) hd hw (by omega)
        (E.F (E.φ k)) (fun A hA => by have := (E.hFrk (E.φ k) A hA).1; omega) Q
        (fun π => E1 B M (embedFin (sampleData hd hw (E.F (E.φ k)) π)))
        (fun π => E0 B M (embedFin (sampleData hd0 hw0 (E.F (E.φ k)) π)))
        (by
          intro π s hE1 _ _ Q₁ Q₂
          have hsw1 := occTime_moveZeroTo_sandwich (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) π Q₁ s
          have hsw2 := occTime_moveZeroTo_sandwich (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) π Q₂ s
          have hdb1 := hE1.1 Q₁
          have hdb2 := hE1.1 Q₂
          have h1_le : occTime hd hw (E.F (E.φ k)) π Q₁ ∅ ≤
              occTime hd hw (E.F (E.φ k)) π Q₁ {⟨0, by omega⟩} + B := by
            have : (occTime hd hw (E.F (E.φ k)) π Q₁ ∅ : ℤ) -
                (occTime hd hw (E.F (E.φ k)) π Q₁ {⟨0, by omega⟩} : ℤ) ≤ (B : ℤ) :=
              (eint_coe_le_coe_iff _ _).mp hdb1.2
            omega
          have h2_le : occTime hd hw (E.F (E.φ k)) π Q₂ ∅ ≤
              occTime hd hw (E.F (E.φ k)) π Q₂ {⟨0, by omega⟩} + B := by
            have : (occTime hd hw (E.F (E.φ k)) π Q₂ ∅ : ℤ) -
                (occTime hd hw (E.F (E.φ k)) π Q₂ {⟨0, by omega⟩} : ℤ) ≤ (B : ℤ) :=
              (eint_coe_le_coe_iff _ _).mp hdb2.2
            omega
          have h12 := hE1.2 Q₁ Q₂
          dsimp only [embedFin, sampleData] at h12 ⊢
          cases hρ : ρ (Q₁, Q₂) with
          | none =>
            rw [hρ] at h12; obtain ⟨z, hz, hze⟩ := h12
            have hz_eq := eint_coe_injective hze
            rw [abs_le] at hz
            refine ⟨(occTime (Nat.zero_le _) hw0 (E.F (E.φ k)) (π * moveZeroTo hd s) Q₁ ∅ : ℤ) -
                    (occTime (Nat.zero_le _) hw0 (E.F (E.φ k)) (π * moveZeroTo hd s) Q₂ ∅ : ℤ),
              ?_, rfl⟩
            have h1_eq : (⟨0, by omega⟩ : Fin 1) = (0 : Fin 1) := rfl
            rw [h1_eq] at hsw1 hsw2 h1_le h2_le
            rw [abs_le]; omega
          | some b =>
            cases b
            · rw [hρ] at h12
              have hlt : (occTime hd hw (E.F (E.φ k)) π Q₁ {⟨0, by omega⟩} : ℤ) -
                  (occTime hd hw (E.F (E.φ k)) π Q₂ {⟨0, by omega⟩} : ℤ) < -(M : ℤ) :=
                (eint_coe_lt_coe_iff _ _).mp h12
              exact (eint_coe_lt_coe_iff _ _).mpr (by omega :
                (occTime (Nat.zero_le _) hw0 (E.F (E.φ k)) (π * moveZeroTo hd s) Q₁ ∅ : ℤ) -
                (occTime (Nat.zero_le _) hw0 (E.F (E.φ k)) (π * moveZeroTo hd s) Q₂ ∅ : ℤ) <
                -((M - B - 1 : ℕ) : ℤ))
            · rw [hρ] at h12
              have hgt : (M : ℤ) < (occTime hd hw (E.F (E.φ k)) π Q₁ {⟨0, by omega⟩} : ℤ) -
                  (occTime hd hw (E.F (E.φ k)) π Q₂ {⟨0, by omega⟩} : ℤ) :=
                WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp h12)
              exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (by omega)))
      have hins_r : ∑ π : Equiv.Perm (Fin (E.seq (E.φ k))),
          g (embedFin (sampleData hd hw (E.F (E.φ k)) π)) ≤
          ∑ π : Equiv.Perm (Fin (E.seq (E.φ k))),
            (if E0 B M (embedFin (sampleData hd0 hw0 (E.F (E.φ k)) π)) then (1 : ℝ) else 0) := by
        have hlhs : ∑ π : Equiv.Perm (Fin (E.seq (E.φ k))),
            g (embedFin (sampleData hd hw (E.F (E.φ k)) π)) =
            ((∑ π : Equiv.Perm (Fin (E.seq (E.φ k))),
              if E1 B M (embedFin (sampleData hd hw (E.F (E.φ k)) π))
              then occTime hd hw (E.F (E.φ k)) π Q ∅ - occTime hd hw (E.F (E.φ k)) π Q {⟨0, by omega⟩}
              else 0 : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl (fun π _ => ?_)
          by_cases he : E1 B M (embedFin (sampleData hd hw (E.F (E.φ k)) π))
          · dsimp only [g]; rw [if_pos he, if_pos he]
            have hge := occTime_anti_horiz hd hw (E.F (E.φ k)) π Q (Finset.empty_subset {0})
            rw [show ({⟨0, by omega⟩} : Finset (Fin 1)) = {0} from rfl]
            change (((occTime hd hw (E.F (E.φ k)) π Q ∅ : ℤ) -
              (occTime hd hw (E.F (E.φ k)) π Q {0} : ℤ) : ℤ) : ℝ) =
              ((occTime hd hw (E.F (E.φ k)) π Q ∅ -
                occTime hd hw (E.F (E.φ k)) π Q {0} : ℕ) : ℝ)
            rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub hge]
          · dsimp only [g]; rw [if_neg he, if_neg he, Nat.cast_zero]
        have hrhs : ∑ π : Equiv.Perm (Fin (E.seq (E.φ k))),
            (if E0 B M (embedFin (sampleData hd0 hw0 (E.F (E.φ k)) π)) then (1 : ℝ) else 0) =
            ((∑ π : Equiv.Perm (Fin (E.seq (E.φ k))),
              if E0 B M (embedFin (sampleData hd0 hw0 (E.F (E.φ k)) π)) then (1 : ℕ) else 0 : ℕ) : ℝ) := by
          rw [Nat.cast_sum]; congr 1; funext π; split_ifs <;> simp
        rw [hlhs, hrhs]; exact_mod_cast hins
      exact div_le_div_of_nonneg_right hins_r (by positivity)
    have hlim_ineq := le_of_tendsto_of_tendsto ht1 ht2 hfin
    refine hlim_ineq.trans_eq' ?_
    congr 1; funext ω; dsimp only [g]; split_ifs <;> ring
  -- Step B: For every `B ≥ 1`, let `M → ∞` via finite-set approximation!
  let E1inf (B : ℕ) (ω : ExtSpace (DataI Ps L 1) (DataK L 1)) : Prop :=
    tauOf ω = ρ ∧
    (∀ Q' : Label Ps L,
      (0 : EInt) ≤ ω.1 ((Q', ∅), (Q', {0})) ∧ ω.1 ((Q', ∅), (Q', {0})) ≤ ((B : ℤ) : EInt)) ∧
    (∀ Q₁ Q₂ : Label Ps L, ρ (Q₁, Q₂) = none →
      ∃ z : ℤ, |z| ≤ (B : ℤ) ∧ ω.1 ((Q₁, {0}), (Q₂, {0})) = (z : EInt))
  have hB_bound : ∀ B : ℕ, 1 ≤ B →
      ∑' ω, (if E1inf B ω then (E.ν 1 ω).toReal * (eintToInt (ω.1 ((Q, ∅), (Q, {0}))) : ℝ) else 0) ≤ pρ := by
    intro B hB
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    -- Finite set `S₁` carrying `> 1 - ε / (2B)` of `ν 1`, and `S₀` carrying `> 1 - ε / 2` of `ν 0`.
    have hts1 : ∑' ω, (E.ν 1 ω).toReal = 1 := by
      have := (ENNReal.tsum_toReal_eq (f := fun ω => E.ν 1 ω) (fun ω => PMF.apply_ne_top _ ω)).symm
      rw [PMF.tsum_coe, ENNReal.toReal_one] at this; exact this
    have hts0 : ∑' ω, (E.ν 0 ω).toReal = 1 := by
      have := (ENNReal.tsum_toReal_eq (f := fun ω => E.ν 0 ω) (fun ω => PMF.apply_ne_top _ ω)).symm
      rw [PMF.tsum_coe, ENNReal.toReal_one] at this; exact this
    obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hsumm₁.hasSum) (ε / (2 * B)) (by positivity))
    obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hsumm₀.hasSum) (ε / 2) (by positivity))
    have hS₁_c := hS₁ S₁ Finset.Subset.rfl; rw [Real.dist_eq, abs_lt, hts1] at hS₁_c
    have hS₀_c := hS₀ S₀ Finset.Subset.rfl; rw [Real.dist_eq, abs_lt, hts0] at hS₀_c
    -- Pick `M` larger than all finite entries on `S₁ ∪ S₀` and `2 * B + 1`.
    let rad1 : ExtSpace (DataI Ps L 1) (DataK L 1) → ℕ := extRad
    let rad0 : ExtSpace (DataI Ps L 0) (DataK L 0) → ℕ := extRad
    let M : ℕ := max (2 * B + 1) (max (S₁.sup rad1) (S₀.sup rad0)) + B + 2
    -- On `S₁`, `E1inf B ω` (with `ν 1 ω ≠ 0`) implies `E1 B M ω`!
    have hS₁_imp : ∀ ω ∈ S₁, E.ν 1 ω ≠ 0 → E1inf B ω → E1 B M ω := by
      intro ω _ hωne ⟨hτ, hdb, hfin⟩
      refine ⟨hdb, fun Q₁ Q₂ => ?_⟩
      have hτ12 := congrFun hτ (Q₁, Q₂)
      rw [← E.supp_tau_col_eq hωne Q₁ Q₂ {0}] at hτ12
      cases hρ : ρ (Q₁, Q₂) with
      | none => exact hfin Q₁ Q₂ hρ
      | some b =>
        rw [hρ] at hτ12
        cases b
        · rw [(eintRel_eq_some_false_iff _).mp hτ12]; exact WithBot.bot_lt_coe _
        · rw [(eintRel_eq_some_true_iff _).mp hτ12]; exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
    -- On `S₀`, `E0 B M ω` implies `tauOf ω = ρ`!
    have hS₀_imp : ∀ ω ∈ S₀, E0 B M ω → tauOf ω = ρ := by
      intro ω hωS h0
      funext ⟨Q₁, Q₂⟩
      have hrad : rad0 ω ≤ S₀.sup rad0 := Finset.le_sup hωS
      have h12 := h0 Q₁ Q₂
      dsimp only [tauOf]
      cases hρ : ρ (Q₁, Q₂) with
      | none =>
        rw [hρ] at h12; obtain ⟨z, _, hze⟩ := h12
        rw [hze]; rfl
      | some b =>
        rw [hρ] at h12
        cases b
        · cases hv : ω.1 ((Q₁, ∅), (Q₂, ∅)) using WithBot.recBotCoe with
          | bot => rfl
          | coe c =>
            cases c using WithTop.recTopCoe with
            | top => rw [hv] at h12; exact (not_lt_of_ge le_top h12).elim
            | coe z =>
              have hzn : z.natAbs ≤ S₀.sup rad0 := (eintNatAbs_le_extRad ω ((Q₁, ∅), (Q₂, ∅)) hv).trans hrad
              have hza : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
              rw [hv] at h12
              have : z < -((M - B - 1 : ℕ) : ℤ) := (eint_coe_lt_coe_iff _ _).mp h12
              have : S₀.sup rad0 + B + 2 ≤ M := by omega
              omega
        · cases hv : ω.1 ((Q₁, ∅), (Q₂, ∅)) using WithBot.recBotCoe with
          | bot => rw [hv] at h12; exact (not_lt_of_ge bot_le h12).elim
          | coe c =>
            cases c using WithTop.recTopCoe with
            | top => rfl
            | coe z =>
              have hzn : z.natAbs ≤ S₀.sup rad0 := (eintNatAbs_le_extRad ω ((Q₁, ∅), (Q₂, ∅)) hv).trans hrad
              have hza : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
              rw [hv] at h12
              have : ((M - B - 1 : ℕ) : ℤ) < z := (eint_coe_lt_coe_iff _ _).mp h12
              have : S₀.sup rad0 + B + 2 ≤ M := by omega
              omega
    -- Tail bounds on `S₁ᶜ` and `S₀ᶜ`.
    have htail1 : ∑' ω, (if ω ∉ S₁ then (E.ν 1 ω).toReal else 0) < ε / (2 * B) := by
      have hsp := tsum_split_finset (fun ω => ENNReal.toReal_nonneg (a := E.ν 1 ω)) hsumm₁ S₁
      linarith
    have htail0 : ∑' ω, (if ω ∉ S₀ then (E.ν 0 ω).toReal else 0) < ε / 2 := by
      have hsp := tsum_split_finset (fun ω => ENNReal.toReal_nonneg (a := E.ν 0 ω)) hsumm₀ S₀
      linarith
    have hLHS_le : ∑' ω, (if E1inf B ω then (E.ν 1 ω).toReal * (eintToInt (ω.1 ((Q, ∅), (Q, {0}))) : ℝ) else 0) ≤
        (∑' ω, (if E1 B M ω then (E.ν 1 ω).toReal * (eintToInt (ω.1 ((Q, ∅), (Q, {0}))) : ℝ) else 0)) +
        (B : ℝ) * ∑' ω, (if ω ∉ S₁ then (E.ν 1 ω).toReal else 0) := by
      have hsE1 : Summable (fun ω => if E1 B M ω then (E.ν 1 ω).toReal * (eintToInt (ω.1 ((Q, ∅), (Q, {0}))) : ℝ) else 0) :=
        Summable.of_nonneg_of_le
          (fun ω => by
            split_ifs with h1
            · obtain ⟨ha, hb⟩ := h1.1 Q
              cases hv : ω.1 ((Q, ∅), (Q, {0})) using WithBot.recBotCoe with
              | bot => rw [hv] at ha; exact (not_le_of_gt (WithBot.bot_lt_coe _) ha).elim
              | coe b =>
                cases b using WithTop.recTopCoe with
                | top => rw [hv] at hb; exact (not_le_of_gt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)) hb).elim
                | coe z =>
                  rw [hv] at ha; have : 0 ≤ z := (eint_coe_le_coe_iff _ _).mp ha
                  dsimp [eintToInt]; positivity
            · positivity)
          (fun ω => by
            split_ifs with h1
            · obtain ⟨ha, hb⟩ := h1.1 Q
              cases hv : ω.1 ((Q, ∅), (Q, {0})) using WithBot.recBotCoe with
              | bot => rw [hv] at ha; exact (not_le_of_gt (WithBot.bot_lt_coe _) ha).elim
              | coe b =>
                cases b using WithTop.recTopCoe with
                | top => rw [hv] at hb; exact (not_le_of_gt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)) hb).elim
                | coe z =>
                  rw [hv] at hb; have : z ≤ (B : ℤ) := (eint_coe_le_coe_iff _ _).mp hb
                  dsimp [eintToInt]
                  exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) ENNReal.toReal_nonneg
            · positivity)
          (hsumm₁.mul_right (B : ℝ))
      have hsE1inf : Summable (fun ω => if E1inf B ω then (E.ν 1 ω).toReal * (eintToInt (ω.1 ((Q, ∅), (Q, {0}))) : ℝ) else 0) :=
        Summable.of_nonneg_of_le
          (fun ω => by
            split_ifs with h1
            · obtain ⟨ha, hb⟩ := h1.2.1 Q
              cases hv : ω.1 ((Q, ∅), (Q, {0})) using WithBot.recBotCoe with
              | bot => rw [hv] at ha; exact (not_le_of_gt (WithBot.bot_lt_coe _) ha).elim
              | coe b =>
                cases b using WithTop.recTopCoe with
                | top => rw [hv] at hb; exact (not_le_of_gt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)) hb).elim
                | coe z =>
                  rw [hv] at ha; have : 0 ≤ z := (eint_coe_le_coe_iff _ _).mp ha
                  dsimp [eintToInt]; positivity
            · positivity)
          (fun ω => by
            split_ifs with h1
            · obtain ⟨ha, hb⟩ := h1.2.1 Q
              cases hv : ω.1 ((Q, ∅), (Q, {0})) using WithBot.recBotCoe with
              | bot => rw [hv] at ha; exact (not_le_of_gt (WithBot.bot_lt_coe _) ha).elim
              | coe b =>
                cases b using WithTop.recTopCoe with
                | top => rw [hv] at hb; exact (not_le_of_gt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)) hb).elim
                | coe z =>
                  rw [hv] at hb; have : z ≤ (B : ℤ) := (eint_coe_le_coe_iff _ _).mp hb
                  dsimp [eintToInt]
                  exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) ENNReal.toReal_nonneg
            · positivity)
          (hsumm₁.mul_right (B : ℝ))
      have hsTail : Summable (fun ω => (B : ℝ) * (if ω ∉ S₁ then (E.ν 1 ω).toReal else 0)) :=
        (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun ω => by by_cases h : ω ∉ S₁ <;> simp [h, ENNReal.toReal_nonneg]) hsumm₁).mul_left (B : ℝ)
      rw [← tsum_mul_left, ← hsE1.tsum_add hsTail]
      refine hsE1inf.tsum_le_tsum (fun ω => ?_) (hsE1.add hsTail)
      by_cases hω0 : E.ν 1 ω = 0
      · simp [hω0]
      · by_cases hω1 : E1inf B ω
        · by_cases hS : ω ∈ S₁
          · have := hS₁_imp ω hS hω0 hω1
            simp [hω1, this, hS]
          · have hb_nn : 0 ≤ (E.ν 1 ω).toReal * (eintToInt (ω.1 ((Q, ∅), (Q, {0}))) : ℝ) := by
              obtain ⟨ha, hb⟩ := hω1.2.1 Q
              cases hv : ω.1 ((Q, ∅), (Q, {0})) using WithBot.recBotCoe with
              | bot => rw [hv] at ha; exact (not_le_of_gt (WithBot.bot_lt_coe _) ha).elim
              | coe b =>
                cases b using WithTop.recTopCoe with
                | top => rw [hv] at hb; exact (not_le_of_gt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)) hb).elim
                | coe z =>
                  rw [hv] at ha; have : 0 ≤ z := (eint_coe_le_coe_iff _ _).mp ha
                  dsimp [eintToInt]; positivity
            have hb_le : (eintToInt (ω.1 ((Q, ∅), (Q, {0}))) : ℝ) ≤ (B : ℝ) := by
              obtain ⟨ha, hb⟩ := hω1.2.1 Q
              cases hv : ω.1 ((Q, ∅), (Q, {0})) using WithBot.recBotCoe with
              | bot => rw [hv] at ha; exact (not_le_of_gt (WithBot.bot_lt_coe _) ha).elim
              | coe b =>
                cases b using WithTop.recTopCoe with
                | top => rw [hv] at hb; exact (not_le_of_gt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)) hb).elim
                | coe z =>
                  rw [hv] at hb; dsimp [eintToInt]
                  have : z ≤ (B : ℤ) := (eint_coe_le_coe_iff _ _).mp hb
                  exact_mod_cast this
            simp only [hω1, hS, not_false_eq_true, ↓reduceIte]
            have h1_nn : 0 ≤ (if E1 B M ω then (E.ν 1 ω).toReal * (eintToInt (ω.1 ((Q, ∅), (Q, {0}))) : ℝ) else 0) := by
              split_ifs; exact hb_nn; exact le_rfl
            nlinarith [ENNReal.toReal_nonneg (a := E.ν 1 ω)]
        · simp only [hω1, ↓reduceIte]
          apply add_nonneg
          · split_ifs with h1
            · obtain ⟨ha, hb⟩ := h1.1 Q
              cases hv : ω.1 ((Q, ∅), (Q, {0})) using WithBot.recBotCoe with
              | bot => rw [hv] at ha; exact (not_le_of_gt (WithBot.bot_lt_coe _) ha).elim
              | coe b =>
                cases b using WithTop.recTopCoe with
                | top => rw [hv] at hb; exact (not_le_of_gt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)) hb).elim
                | coe z =>
                  rw [hv] at ha; have : 0 ≤ z := (eint_coe_le_coe_iff _ _).mp ha
                  dsimp [eintToInt]; positivity
            · positivity
          · apply mul_nonneg (by positivity); split_ifs <;> positivity
    have hRHS_le : ∑' ω, (if E0 B M ω then (E.ν 0 ω).toReal else 0) ≤
        pρ + ∑' ω, (if ω ∉ S₀ then (E.ν 0 ω).toReal else 0) := by
      have hsE0 : Summable (fun ω => if E0 B M ω then (E.ν 0 ω).toReal else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun ω => by by_cases h : E0 B M ω <;> simp [h, ENNReal.toReal_nonneg]) hsumm₀
      have hsρ : Summable (fun ω => if tauOf ω = ρ then (E.ν 0 ω).toReal else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun ω => by by_cases h : tauOf ω = ρ <;> simp [h, ENNReal.toReal_nonneg]) hsumm₀
      have hsT0 : Summable (fun ω => if ω ∉ S₀ then (E.ν 0 ω).toReal else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun ω => by by_cases h : ω ∉ S₀ <;> simp [h, ENNReal.toReal_nonneg]) hsumm₀
      rw [← hsρ.tsum_add hsT0]
      refine hsE0.tsum_le_tsum (fun ω => ?_) (hsρ.add hsT0)
      by_cases hS : ω ∈ S₀
      · by_cases h0 : E0 B M ω
        · simp [h0, hS₀_imp ω hS h0, hS]
        · simp only [h0, hS, not_true_eq_false, ↓reduceIte, add_zero]; split_ifs <;> positivity
      · by_cases h0 : E0 B M ω
        · simp only [h0, hS, not_false_eq_true, ↓reduceIte]; split_ifs <;> linarith [ENNReal.toReal_nonneg (a := E.ν 0 ω)]
        · simp only [h0, hS, not_false_eq_true, ↓reduceIte]; split_ifs <;> linarith [ENNReal.toReal_nonneg (a := E.ν 0 ω)]
    have hmid := hBM_bound B M hB (by omega)
    have herr1 : (B : ℝ) * ∑' ω, (if ω ∉ S₁ then (E.ν 1 ω).toReal else 0) < ε / 2 := by
      have : (B : ℝ) * (ε / (2 * (B : ℝ))) = ε / 2 := by field_simp [hB_pos.ne']
      calc (B : ℝ) * ∑' ω, (if ω ∉ S₁ then (E.ν 1 ω).toReal else 0)
          < (B : ℝ) * (ε / (2 * B)) := mul_lt_mul_of_pos_left htail1 hB_pos
        _ = ε / 2 := this
    linarith
  -- Step C: Apply directly to the given finite set `S`!
  let rad (ω : ExtSpace (DataI Ps L 1) (DataK L 1)) : ℕ := Finset.univ.sup (fun i =>
    match ω.1 i with | ⊥ => 0 | ⊤ => 0 | (k : ℤ) => k.natAbs)
  let B : ℕ := max 1 (S.sup rad)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hsE1inf : Summable (fun ω => if E1inf B ω then (E.ν 1 ω).toReal * (eintToInt (ω.1 ((Q, ∅), (Q, {0}))) : ℝ) else 0) :=
    Summable.of_nonneg_of_le
      (fun ω => by
        split_ifs with h1
        · obtain ⟨ha, hb⟩ := h1.2.1 Q
          cases hv : ω.1 ((Q, ∅), (Q, {0})) using WithBot.recBotCoe with
          | bot => rw [hv] at ha; exact (not_le_of_gt (WithBot.bot_lt_coe _) ha).elim
          | coe b =>
            cases b using WithTop.recTopCoe with
            | top => rw [hv] at hb; exact (not_le_of_gt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)) hb).elim
            | coe z =>
              rw [hv] at ha; have : 0 ≤ z := (eint_coe_le_coe_iff _ _).mp ha
              dsimp [eintToInt]; positivity
        · positivity)
      (fun ω => by
        split_ifs with h1
        · obtain ⟨ha, hb⟩ := h1.2.1 Q
          cases hv : ω.1 ((Q, ∅), (Q, {0})) using WithBot.recBotCoe with
          | bot => rw [hv] at ha; exact (not_le_of_gt (WithBot.bot_lt_coe _) ha).elim
          | coe b =>
            cases b using WithTop.recTopCoe with
            | top => rw [hv] at hb; exact (not_le_of_gt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)) hb).elim
            | coe z =>
              rw [hv] at hb; have : z ≤ (B : ℤ) := (eint_coe_le_coe_iff _ _).mp hb
              dsimp [eintToInt]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) ENNReal.toReal_nonneg
        · positivity)
      (hsumm₁.mul_right (B : ℝ))
  have hS_le : ∑ ω ∈ S, (if tauOf ω = ρ then (E.ν 1 ω).toReal * (eintToInt (ω.1 ((Q, ∅), (Q, {0}))) : ℝ) else 0) ≤
      ∑ ω ∈ S, (if E1inf B ω then (E.ν 1 ω).toReal * (eintToInt (ω.1 ((Q, ∅), (Q, {0}))) : ℝ) else 0) := by
    refine Finset.sum_le_sum (fun ω hωS => ?_)
    by_cases h0 : E.ν 1 ω = 0
    · simp [h0]
    · by_cases hτ : tauOf ω = ρ
      · have hrad : rad ω ≤ B := (Finset.le_sup hωS).trans (le_max_right _ _)
        have hE1 : E1inf B ω := by
          refine ⟨hτ, fun Q' => ?_, fun Q₁ Q₂ hρ => ?_⟩
          · obtain ⟨k, hk⟩ := E.supp_edge_drop_fin_nonneg h0 Q' ∅ 0 (Finset.notMem_empty _)
            have hk_eq : ω.1 ((Q', ∅), (Q', {0})) = ((k : ℤ) : EInt) := hk
            have hkB : k ≤ B := by
              have := Finset.le_sup (f := fun i =>
                match ω.1 i with | ⊥ => 0 | ⊤ => 0 | (z : ℤ) => z.natAbs)
                (Finset.mem_univ ((Q', ∅), (Q', {0})))
              rw [hk_eq] at this; exact this.trans hrad
            rw [hk_eq]
            exact ⟨(eint_coe_le_coe_iff _ _).mpr (Int.natCast_nonneg k),
                   (eint_coe_le_coe_iff _ _).mpr (Int.ofNat_le.mpr hkB)⟩
          · have hτ12 := congrFun hτ (Q₁, Q₂)
            rw [← E.supp_tau_col_eq h0 Q₁ Q₂ {0}, hρ] at hτ12
            obtain ⟨z, hz⟩ := (eintRel_eq_none_iff _).mp hτ12
            have hzB : z.natAbs ≤ B := by
              have := Finset.le_sup (f := fun i =>
                match ω.1 i with | ⊥ => 0 | ⊤ => 0 | (k : ℤ) => k.natAbs)
                (Finset.mem_univ ((Q₁, {0}), (Q₂, {0})))
              rw [hz] at this; exact this.trans hrad
            have hza : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
            exact ⟨z, by omega, hz⟩
        simp [hτ, hE1]
      · simp only [hτ, ↓reduceIte]
        split_ifs with h1
        · obtain ⟨ha, hb⟩ := h1.2.1 Q
          cases hv : ω.1 ((Q, ∅), (Q, {0})) using WithBot.recBotCoe with
          | bot => rw [hv] at ha; exact (not_le_of_gt (WithBot.bot_lt_coe _) ha).elim
          | coe b =>
            cases b using WithTop.recTopCoe with
            | top => rw [hv] at hb; exact (not_le_of_gt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)) hb).elim
            | coe z =>
              rw [hv] at ha; have : 0 ≤ z := (eint_coe_le_coe_iff _ _).mp ha
              dsimp [eintToInt]; positivity
        · exact le_rfl
  exact (hS_le.trans (hsE1inf.sum_le_tsum S (fun ω _ => by
    split_ifs with h1
    · obtain ⟨ha, hb⟩ := h1.2.1 Q
      cases hv : ω.1 ((Q, ∅), (Q, {0})) using WithBot.recBotCoe with
      | bot => rw [hv] at ha; exact (not_le_of_gt (WithBot.bot_lt_coe _) ha).elim
      | coe b =>
        cases b using WithTop.recTopCoe with
        | top => rw [hv] at hb; exact (not_le_of_gt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)) hb).elim
        | coe z =>
          rw [hv] at ha; have : 0 ≤ z := (eint_coe_le_coe_iff _ _).mp ha
          dsimp [eintToInt]; positivity
    · exact le_rfl))).trans (hB_bound B hB1)

/-- **Equation (3): Conditional expected drop bound**.
For every `ρ` with `ν 0 {τ = ρ} > 0` and every label `Q`,
`E_{ν 1}[(H_Q(0) - H_Q(1)) * 1_{τ = ρ}] ≤ ν 0 {τ = ρ}`. -/
theorem cond_drop_bound (ρ : TauType Ps L) (Q : Label Ps L) :
    ∑' ω, (if tauOf ω = ρ then (E.ν 1 ω).toReal * (eintToInt (ω.1 ((Q, ∅), (Q, {0}))) : ℝ) else 0)
    ≤ ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal else 0) :=
  Real.tsum_le_of_sum_le (fun ω => by
    by_cases h0 : E.ν 1 ω = 0
    · simp [h0]
    · by_cases hτ : tauOf ω = ρ
      · simp only [hτ, ↓reduceIte]
        obtain ⟨k, hk⟩ := E.supp_edge_drop_fin_nonneg h0 Q ∅ 0 (Finset.notMem_empty _)
        have : ({0} : Finset (Fin 1)) = insert 0 ∅ := rfl
        rw [this, hk]; dsimp only [eintToInt]
        exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg k)
      · simp [hτ]) (E.cond_drop_bound_sum_le ρ Q)

end ExtractedLimit

end PosetConvergence
