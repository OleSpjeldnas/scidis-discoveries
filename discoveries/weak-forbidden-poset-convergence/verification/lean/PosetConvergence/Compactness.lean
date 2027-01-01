import Mathlib

open scoped BigOperators ENNReal

namespace PosetConvergence

/-! ## Elementary Diagonal Compactness for PMFs on `(WithBot (WithTop ℤ))^d × Bool^f`

This avoids importing/developing Prokhorov's theorem on general compact metric spaces.
The extended integer type `EInt := WithBot (WithTop ℤ)` is countable, so a finite product
`ι → EInt` (or `(ι → EInt) × (κ → Bool)`) is countable.

Given any sequence of probability distributions `P_n` on `(ι → ℤ) × (κ → Bool)` (with finite `ι, κ`),
we extract a single subsequence `φ : ℕ → ℕ` (strictly increasing) along which:
- Every finite cylinder event `C(ω, M)` converges to a real number `p(ω, M) ∈ [0, 1]`.
- `p(ω) := ⨅ M, p(ω, M)` defines a genuine `PMF ((ι → EInt) × (κ → Bool))` (total mass 1).
- Every bounded test function depending only on a finite box `[-M, M]` converges in expectation.
- Monotone/bounded limit laws pass directly from `P_{φ k}` to `p`.
-/

/-- Extended integers `ℤ ∪ {-∞, +∞}`. -/
abbrev EInt := WithBot (WithTop ℤ)

/-- Matching test for a finite integer `z` against an extended integer `a` at cutoff `M`. -/
def eintMatch (M : ℕ) (a : EInt) (z : ℤ) : Prop :=
  match a with
  | ⊥ => z < -(M : ℤ)
  | ⊤ => (M : ℤ) < z
  | (k : ℤ) => z = k

instance (M : ℕ) (a : EInt) (z : ℤ) : Decidable (eintMatch M a z) := by
  cases a using WithBot.recBotCoe with
  | bot => exact inferInstanceAs (Decidable (z < -(M : ℤ)))
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top => exact inferInstanceAs (Decidable ((M : ℤ) < z))
    | coe k => exact inferInstanceAs (Decidable (z = k))

/-- Whether an extended integer has all finite values within `[-M, M]`. -/
def eintInBox (M : ℕ) (a : EInt) : Prop :=
  match a with
  | ⊥ => True
  | ⊤ => True
  | (k : ℤ) => |k| ≤ (M : ℤ)

instance (M : ℕ) (a : EInt) : Decidable (eintInBox M a) := by
  cases a using WithBot.recBotCoe with
  | bot => exact isTrue trivial
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top => exact isTrue trivial
    | coe k => exact inferInstanceAs (Decidable (|k| ≤ (M : ℤ)))

/-- Partition property: for every `M` and every `z : ℤ`, there is a unique `a : EInt`
with `eintInBox M a ∧ eintMatch M a z`. -/
lemma eint_unique_match (M : ℕ) (z : ℤ) :
    ∃! a : EInt, eintInBox M a ∧ eintMatch M a z := by
  by_cases h1 : z < -(M : ℤ)
  · refine ⟨⊥, ⟨trivial, h1⟩, ?_⟩
    rintro a ⟨ha, hm⟩
    cases a using WithBot.recBotCoe with
    | bot => rfl
    | coe b =>
      cases b using WithTop.recTopCoe with
      | top => change (M : ℤ) < z at hm; omega
      | coe k =>
        change |k| ≤ (M : ℤ) at ha
        change z = k at hm
        rw [abs_le] at ha
        omega
  · by_cases h2 : (M : ℤ) < z
    · refine ⟨⊤, ⟨trivial, h2⟩, ?_⟩
      rintro a ⟨ha, hm⟩
      cases a using WithBot.recBotCoe with
      | bot => change z < -(M : ℤ) at hm; omega
      | coe b =>
        cases b using WithTop.recTopCoe with
        | top => rfl
        | coe k =>
          change |k| ≤ (M : ℤ) at ha
          change z = k at hm
          rw [abs_le] at ha
          omega
    · refine ⟨(z : EInt), ⟨?_, rfl⟩, ?_⟩
      · change |z| ≤ (M : ℤ); rw [abs_le]; omega
      · rintro a ⟨_, hm⟩
        cases a using WithBot.recBotCoe with
        | bot => change z < -(M : ℤ) at hm; exact (h1 hm).elim
        | coe b =>
          cases b using WithTop.recTopCoe with
          | top => change (M : ℤ) < z at hm; exact (h2 hm).elim
          | coe k =>
            change z = k at hm
            subst hm; rfl

lemma eintMatch_anti {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (a : EInt) (z : ℤ)
    (hm : eintMatch M₂ a z) : eintMatch M₁ a z := by
  cases a using WithBot.recBotCoe with
  | bot => change z < -(M₂ : ℤ) at hm; change z < -(M₁ : ℤ); omega
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top => change (M₂ : ℤ) < z at hm; change (M₁ : ℤ) < z; omega
    | coe k => exact hm

lemma eintInBox_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (a : EInt)
    (hb : eintInBox M₁ a) : eintInBox M₂ a := by
  cases a using WithBot.recBotCoe with
  | bot => trivial
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top => trivial
    | coe k => change |k| ≤ (M₁ : ℤ) at hb; change |k| ≤ (M₂ : ℤ); omega

/-- The finite set of extended integers in `[-M, M] ∪ {⊥, ⊤}`. -/
def eintBox (M : ℕ) : Finset EInt :=
  insert ⊥ (insert ⊤ ((Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun k : ℤ => (k : EInt))))

lemma mem_eintBox_iff (M : ℕ) (a : EInt) : a ∈ eintBox M ↔ eintInBox M a := by
  cases a using WithBot.recBotCoe with
  | bot => simp [eintBox, eintInBox]
  | coe b =>
    cases b using WithTop.recTopCoe with
    | top => simp [eintBox, eintInBox]
    | coe k =>
      simp only [eintBox, eintInBox, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc,
        WithBot.coe_ne_bot, false_or, WithBot.coe_eq_coe, WithTop.coe_ne_top, WithTop.coe_eq_coe,
        abs_le]
      constructor
      · rintro (h | ⟨j, hj, hj_eq⟩)
        · exfalso; exact WithTop.coe_ne_top (WithBot.coe_injective h)
        · have : j = k := WithTop.coe_injective (WithBot.coe_injective hj_eq)
          subst this; exact hj
      · intro hk; exact Or.inr ⟨k, hk, rfl⟩

/-- Diagonal subsequence extraction for countably many bounded sequences in `[0, 1]`. -/
theorem diagonal_subseq_unit_interval (f : ℕ → ℕ → ℝ)
    (hb : ∀ i n, f i n ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i, ∃ l ∈ Set.Icc (0 : ℝ) 1, Filter.Tendsto (fun k => f i (φ k)) Filter.atTop (nhds l) := by
  classical
  -- Build a decreasing chain of strictly increasing subsequences `ψ i : ℕ → ℕ`.
  have hstep : ∀ (i : ℕ) (g : ℕ → ℕ), StrictMono g →
      ∃ h : ℕ → ℕ, StrictMono h ∧
        ∃ l ∈ Set.Icc (0 : ℝ) 1, Filter.Tendsto (fun k => f i (g (h k))) Filter.atTop (nhds l) := by
    intro i g _
    obtain ⟨l, hl, h, hh, hlim⟩ := isCompact_Icc.tendsto_subseq (fun n => hb i (g n))
    exact ⟨h, hh, l, hl, hlim⟩
  let seqPair : ℕ → {g : ℕ → ℕ // StrictMono g} :=
    Nat.rec
      (let h := hstep 0 id strictMono_id
       ⟨Classical.choose h, (Classical.choose_spec h).1⟩)
      (fun i prev =>
        let h := hstep (i + 1) prev.val prev.property
        ⟨prev.val ∘ Classical.choose h, prev.property.comp (Classical.choose_spec h).1⟩)
  have hconv : ∀ i, ∃ l ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun k => f i ((seqPair i).val k)) Filter.atTop (nhds l) := by
    intro i
    cases i with
    | zero =>
      obtain ⟨l, hl, hlim⟩ := (Classical.choose_spec (hstep 0 id strictMono_id)).2
      exact ⟨l, hl, by simpa [seqPair] using hlim⟩
    | succ i =>
      obtain ⟨l, hl, hlim⟩ := (Classical.choose_spec (hstep (i + 1) (seqPair i).val (seqPair i).property)).2
      exact ⟨l, hl, by simpa [seqPair] using hlim⟩
  have hfactor : ∀ i j, i ≤ j →
      ∃ h : ℕ → ℕ, StrictMono h ∧ (seqPair j).val = (seqPair i).val ∘ h := by
    intro i j hij
    induction hij with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step j _ ih =>
      obtain ⟨h1, hh1, heq1⟩ := ih
      let h2 := Classical.choose (hstep (j + 1) (seqPair j).val (seqPair j).property)
      have hh2 : StrictMono h2 := (Classical.choose_spec (hstep (j + 1) (seqPair j).val (seqPair j).property)).1
      refine ⟨h1 ∘ h2, hh1.comp hh2, ?_⟩
      change (seqPair j).val ∘ h2 = (seqPair i).val ∘ (h1 ∘ h2)
      rw [heq1]
      rfl
  let φ : ℕ → ℕ := fun k => (seqPair k).val k
  have hφ_mono : StrictMono φ := by
    intro a b hab
    obtain ⟨h, hh, heq⟩ := hfactor a b hab.le
    have hge : b ≤ h b := hh.id_le b
    change (seqPair a).val a < (seqPair b).val b
    rw [heq]
    exact (seqPair a).property (lt_of_lt_of_le hab hge)
  refine ⟨φ, hφ_mono, ?_⟩
  intro i
  obtain ⟨l, hl, hlim⟩ := hconv i
  refine ⟨l, hl, ?_⟩
  -- For k ≥ i, φ k is a term of `(seqPair i).val` at an index `g k ≥ k`.
  have htail : ∀ k, i ≤ k → ∃ m ≥ k, φ k = (seqPair i).val m := by
    intro k hik
    obtain ⟨h, hh, heq⟩ := hfactor i k hik
    exact ⟨h k, hh.id_le k, by simp [φ, heq]⟩
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨max i N, fun k hk => ?_⟩
  obtain ⟨m, hm, heq⟩ := htail k (le_trans (le_max_left _ _) hk)
  rw [heq]
  exact hN m (le_trans (le_max_right _ _) (hk.trans hm))

/-- Extended product space for finite integer coordinates `ι` and boolean coordinates `κ`. -/
abbrev ExtSpace (ι κ : Type*) := (ι → EInt) × (κ → Bool)

/-- Finite integer + boolean data space. -/
abbrev FinSpace (ι κ : Type*) := (ι → ℤ) × (κ → Bool)

/-- Cylinder match predicate for `ExtSpace ι κ` at box radius `M`. -/
def cylMatch {ι κ : Type*} (M : ℕ) (ω : ExtSpace ι κ) (x : FinSpace ι κ) : Prop :=
  (∀ i, eintMatch M (ω.1 i) (x.1 i)) ∧ ω.2 = x.2

instance {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : ℕ) (ω : ExtSpace ι κ) (x : FinSpace ι κ) : Decidable (cylMatch M ω x) := by
  unfold cylMatch
  exact inferInstance

/-- Box finset of `ExtSpace ι κ` at radius `M`. -/
def extBox {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (M : ℕ) :
    Finset (ExtSpace ι κ) :=
  (Fintype.piFinset (fun _ : ι => eintBox M)) ×ˢ (Finset.univ : Finset (κ → Bool))

lemma mem_extBox_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : ℕ) (ω : ExtSpace ι κ) :
    ω ∈ extBox M ↔ ∀ i, eintInBox M (ω.1 i) := by
  simp [extBox, Fintype.mem_piFinset, mem_eintBox_iff]

lemma extBox_mono {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : extBox (ι := ι) (κ := κ) M₁ ⊆ extBox M₂ := by
  intro ω hω
  rw [mem_extBox_iff] at hω ⊢
  exact fun i => eintInBox_mono h _ (hω i)

lemma cylMatch_anti {ι κ : Type*} {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    (ω : ExtSpace ι κ) (x : FinSpace ι κ) (hm : cylMatch M₂ ω x) : cylMatch M₁ ω x :=
  ⟨fun i => eintMatch_anti h _ _ (hm.1 i), hm.2⟩

lemma exists_unique_cylMatch {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : ℕ) (x : FinSpace ι κ) :
    ∃! ω : ExtSpace ι κ, ω ∈ extBox M ∧ cylMatch M ω x := by
  let a : ι → EInt := fun i => Classical.choose (eint_unique_match M (x.1 i))
  have ha : ∀ i, eintInBox M (a i) ∧ eintMatch M (a i) (x.1 i) :=
    fun i => (Classical.choose_spec (eint_unique_match M (x.1 i))).1
  have huniq : ∀ i (b : EInt), eintInBox M b ∧ eintMatch M b (x.1 i) → b = a i :=
    fun i b hb => (Classical.choose_spec (eint_unique_match M (x.1 i))).2 b hb
  refine ⟨(a, x.2), ⟨(mem_extBox_iff M _).mpr (fun i => (ha i).1), ⟨fun i => (ha i).2, rfl⟩⟩, ?_⟩
  rintro ω ⟨hωb, ⟨hωm, hω2⟩⟩
  refine Prod.ext ?_ hω2
  funext i
  exact huniq i (ω.1 i) ⟨(mem_extBox_iff M _).mp hωb i, hωm i⟩

/-- Given a sequence of PMFs on `FinSpace ι κ`, extract a strictly increasing subsequence
along which every cylinder probability `P_{φ k}(cylMatch M ω)` converges, AND the limiting
singleton probabilities `p(ω) = inf_M lim_k P_{φ k}(cylMatch M ω)` form a genuine `PMF`
on `ExtSpace ι κ`. -/
theorem extract_limiting_pmf {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (μ : ℕ → PMF (FinSpace ι κ)) :
    ∃ (φ : ℕ → ℕ) (ν : PMF (ExtSpace ι κ)) (pCyl : ExtSpace ι κ → ℕ → ℝ),
      StrictMono φ ∧
      (∀ ω M, Filter.Tendsto
        (fun k => (∑' x, if cylMatch M ω x then (μ (φ k) x).toReal else 0))
        Filter.atTop (nhds (pCyl ω M))) ∧
      (∀ ω, Filter.Tendsto (fun M => pCyl ω M) Filter.atTop (nhds (ν ω).toReal)) ∧
      (∀ ω M, (ν ω).toReal ≤ pCyl ω M) ∧
      (∀ ω M₁ M₂, M₁ ≤ M₂ → pCyl ω M₂ ≤ pCyl ω M₁) := by
  classical
  -- Probability of a cylinder event under `μ n`.
  let Pcyl (n : ℕ) (ω : ExtSpace ι κ) (M : ℕ) : ℝ :=
    ((μ n).toOuterMeasure {x | cylMatch M ω x}).toReal
  have hPcyl_eq : ∀ n ω M,
      Pcyl n ω M = ∑' x, if cylMatch M ω x then (μ n x).toReal else 0 := by
    intro n ω M
    simp only [Pcyl, PMF.toOuterMeasure_apply]
    rw [ENNReal.tsum_toReal_eq (fun x => by
      by_cases h : cylMatch M ω x
      · simp [h, PMF.apply_ne_top]
      · simp [h])]
    congr 1; funext x
    by_cases h : cylMatch M ω x <;> simp [h]
  have houter_le_one : ∀ (n : ℕ) (s : Set (FinSpace ι κ)), (μ n).toOuterMeasure s ≤ 1 := by
    intro n s
    calc (μ n).toOuterMeasure s
        ≤ (μ n).toOuterMeasure Set.univ := (μ n).toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := by simp [PMF.toOuterMeasure_apply]
  have hPcyl_mem : ∀ n ω M, Pcyl n ω M ∈ Set.Icc (0 : ℝ) 1 := by
    intro n ω M
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (houter_le_one n _)).trans_eq ENNReal.toReal_one
  -- Index `ExtSpace ι κ × ℕ` by `ℕ` (countable!).
  have hcnt : Countable (ExtSpace ι κ × ℕ) := inferInstance
  obtain ⟨e, he⟩ := exists_surjective_nat (ExtSpace ι κ × ℕ)
  -- Also include marginal exact-value events `x.1 i = k` for the tightness proof!
  -- Actually, they are finite sums over `extBox`, wait: `∑_{|k| > M0} P(x.1 i = k)` is bounded by
  -- `1 - ∑_{|k| ≤ M0} P(x.1 i = k)`! So we just include `{x | x.1 i = k}` in the diagonalization!
  let Test := (ExtSpace ι κ × ℕ) ⊕ (ι × ℤ)
  have hTest_surj := exists_surjective_nat Test
  obtain ⟨enc, henc⟩ := hTest_surj
  let f : ℕ → ℕ → ℝ := fun idx n =>
    match enc idx with
    | Sum.inl (ω, M) => Pcyl n ω M
    | Sum.inr (i, k) => ((μ n).toOuterMeasure {x | x.1 i = k}).toReal
  have hf_mem : ∀ idx n, f idx n ∈ Set.Icc (0 : ℝ) 1 := by
    intro idx n
    dsimp [f]
    cases enc idx with
    | inl p => exact hPcyl_mem n p.1 p.2
    | inr p =>
      exact ⟨ENNReal.toReal_nonneg,
        (ENNReal.toReal_mono ENNReal.one_ne_top (houter_le_one n _)).trans_eq ENNReal.toReal_one⟩
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := diagonal_subseq_unit_interval f hf_mem
  -- Extract limits for cylinders and coordinate marginals.
  have hcyl_exists : ∀ ω M, ∃ l ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun k => Pcyl (φ k) ω M) Filter.atTop (nhds l) := by
    intro ω M
    obtain ⟨idx, hidx⟩ := henc (Sum.inl (ω, M))
    obtain ⟨l, hl, hlim⟩ := hφ_lim idx
    refine ⟨l, hl, ?_⟩
    simpa [f, hidx] using hlim
  have hmarg_exists : ∀ i k, ∃ l ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun t => ((μ (φ t)).toOuterMeasure {x | x.1 i = k}).toReal)
        Filter.atTop (nhds l) := by
    intro i k
    obtain ⟨idx, hidx⟩ := henc (Sum.inr (i, k))
    obtain ⟨l, hl, hlim⟩ := hφ_lim idx
    refine ⟨l, hl, ?_⟩
    simpa [f, hidx] using hlim
  let pCyl (ω : ExtSpace ι κ) (M : ℕ) : ℝ := Classical.choose (hcyl_exists ω M)
  have hpCyl_mem : ∀ ω M, pCyl ω M ∈ Set.Icc (0 : ℝ) 1 :=
    fun ω M => (Classical.choose_spec (hcyl_exists ω M)).1
  have hpCyl_lim : ∀ ω M, Filter.Tendsto (fun k => Pcyl (φ k) ω M) Filter.atTop (nhds (pCyl ω M)) :=
    fun ω M => (Classical.choose_spec (hcyl_exists ω M)).2
  let pMarg (i : ι) (k : ℤ) : ℝ := Classical.choose (hmarg_exists i k)
  have hpMarg_mem : ∀ i k, pMarg i k ∈ Set.Icc (0 : ℝ) 1 :=
    fun i k => (Classical.choose_spec (hmarg_exists i k)).1
  have hpMarg_lim : ∀ i k,
      Filter.Tendsto (fun t => ((μ (φ t)).toOuterMeasure {x | x.1 i = k}).toReal)
        Filter.atTop (nhds (pMarg i k)) :=
    fun i k => (Classical.choose_spec (hmarg_exists i k)).2
  -- Monotonicity of pCyl in M.
  have hPcyl_anti : ∀ n ω {M₁ M₂}, M₁ ≤ M₂ → Pcyl n ω M₂ ≤ Pcyl n ω M₁ := by
    intro n ω M₁ M₂ hM
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (houter_le_one n _)) ?_
    exact (μ n).toOuterMeasure.mono (fun x hx => cylMatch_anti hM ω x hx)
  have hpCyl_anti : ∀ ω {M₁ M₂}, M₁ ≤ M₂ → pCyl ω M₂ ≤ pCyl ω M₁ := by
    intro ω M₁ M₂ hM
    exact le_of_tendsto_of_tendsto (hpCyl_lim ω M₂) (hpCyl_lim ω M₁)
      (Filter.Eventually.of_forall (fun k => hPcyl_anti (φ k) ω hM))
  -- Define singleton probability `p ω = ⨅ M, pCyl ω M`.
  let p (ω : ExtSpace ι κ) : ℝ := ⨅ M : ℕ, pCyl ω M
  have hp_bdd : ∀ ω, BddBelow (Set.range (pCyl ω)) :=
    fun ω => ⟨0, by rintro _ ⟨M, rfl⟩; exact (hpCyl_mem ω M).1⟩
  have hp_le : ∀ ω M, p ω ≤ pCyl ω M := fun ω M => ciInf_le (hp_bdd ω) M
  have hp_nonneg : ∀ ω, 0 ≤ p ω := fun ω => le_ciInf (fun M => (hpCyl_mem ω M).1)
  have hp_lim : ∀ ω, Filter.Tendsto (fun M => pCyl ω M) Filter.atTop (nhds (p ω)) :=
    fun ω => tendsto_atTop_ciInf (fun M₁ M₂ h => hpCyl_anti ω h) (hp_bdd ω)
  -- For each M, the finite sum of `pCyl ω M` over `extBox M` equals 1.
  have hsum_box : ∀ M, ∑ ω ∈ extBox M, pCyl ω M = 1 := by
    intro M
    have hfin_eq : ∀ n, ∑ ω ∈ extBox M, Pcyl n ω M = 1 := by
      intro n
      have hsum_enn : ∑ ω ∈ extBox M, (μ n).toOuterMeasure {x | cylMatch M ω x} = 1 := by
        have hpart : ∀ x : FinSpace ι κ,
            ∑ ω ∈ extBox M, ({x' : FinSpace ι κ | cylMatch M ω x'}.indicator (μ n) x) = μ n x := by
          intro x
          obtain ⟨ω₀, ⟨hω₀b, hω₀m⟩, hω₀u⟩ := exists_unique_cylMatch M x
          rw [Finset.sum_eq_single ω₀]
          · simp [hω₀m]
          · intro ω hω hne
            have : ¬ cylMatch M ω x := fun hm => hne (hω₀u ω ⟨hω, hm⟩)
            simp [this]
          · intro hnot; exact (hnot hω₀b).elim
        simp only [PMF.toOuterMeasure_apply]
        calc ∑ ω ∈ extBox M, ∑' x : FinSpace ι κ, ({x' | cylMatch M ω x'}.indicator (μ n) x)
            = ∑' x : FinSpace ι κ, ∑ ω ∈ extBox M, ({x' | cylMatch M ω x'}.indicator (μ n) x) :=
              (Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)).symm
          _ = ∑' x : FinSpace ι κ, μ n x := by
              congr 1; funext x
              exact hpart x
          _ = 1 := PMF.tsum_coe (μ n)
      calc ∑ ω ∈ extBox M, Pcyl n ω M
          = (∑ ω ∈ extBox M, (μ n).toOuterMeasure {x | cylMatch M ω x}).toReal := by
            rw [ENNReal.toReal_sum]
            intro ω _
            exact ne_top_of_le_ne_top ENNReal.one_ne_top (houter_le_one n _)
        _ = (1 : ℝ≥0∞).toReal := by rw [hsum_enn]
        _ = 1 := ENNReal.toReal_one
    have hlim_sum : Filter.Tendsto (fun k => ∑ ω ∈ extBox M, Pcyl (φ k) ω M)
        Filter.atTop (nhds (∑ ω ∈ extBox M, pCyl ω M)) :=
      tendsto_finsetSum _ (fun ω _ => hpCyl_lim ω M)
    have hconst : (fun k => ∑ ω ∈ extBox M, Pcyl (φ k) ω M) = fun _ => (1 : ℝ) :=
      funext (fun k => hfin_eq (φ k))
    rw [hconst] at hlim_sum
    exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
  -- Every finite sum of `p ω` is at most 1.
  have hsum_le_one : ∀ S : Finset (ExtSpace ι κ), ∑ ω ∈ S, p ω ≤ 1 := by
    intro S
    -- Choose M large enough that `S ⊆ extBox M`.
    let M : ℕ := S.sup (fun ω => Finset.univ.sup (fun i =>
      match ω.1 i with
      | ⊥ => 0
      | ⊤ => 0
      | (k : ℤ) => k.natAbs))
    have hSsub : S ⊆ extBox M := by
      intro ω hω
      rw [mem_extBox_iff]
      intro i
      cases h : ω.1 i using WithBot.recBotCoe with
      | bot => trivial
      | coe b =>
        cases b using WithTop.recTopCoe with
        | top => trivial
        | coe k =>
          change |k| ≤ (M : ℤ)
          have h1 : k.natAbs ≤ Finset.univ.sup (fun j =>
              match ω.1 j with
              | ⊥ => 0 | ⊤ => 0 | (z : ℤ) => z.natAbs) := by
            have := Finset.le_sup (f := fun j =>
              match ω.1 j with
              | ⊥ => 0 | ⊤ => 0 | (z : ℤ) => z.natAbs) (Finset.mem_univ i)
            simpa [h] using this
          have h2 := Finset.le_sup (f := fun ω' => Finset.univ.sup (fun j =>
              match ω'.1 j with
              | ⊥ => 0 | ⊤ => 0 | (z : ℤ) => z.natAbs)) hω
          have h3 : k.natAbs ≤ M := h1.trans h2
          have : (k.natAbs : ℤ) = |k| := Int.natCast_natAbs k
          omega
    calc ∑ ω ∈ S, p ω
        ≤ ∑ ω ∈ S, pCyl ω M := Finset.sum_le_sum (fun ω _ => hp_le ω M)
      _ ≤ ∑ ω ∈ extBox M, pCyl ω M :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun ω _ _ => (hpCyl_mem ω M).1)
      _ = 1 := hsum_box M
  -- Marginal summability for each coordinate `i : ι`.
  have hmarg_sum_le : ∀ (i : ι) (T : Finset ℤ), ∑ k ∈ T, pMarg i k ≤ 1 := by
    intro i T
    have hfin_le : ∀ n, ∑ k ∈ T, ((μ n).toOuterMeasure {x | x.1 i = k}).toReal ≤ 1 := by
      intro n
      have hsum_enn : ∑ k ∈ T, (μ n).toOuterMeasure {x | x.1 i = k} ≤ 1 := by
        simp only [PMF.toOuterMeasure_apply]
        rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        calc ∑' x : FinSpace ι κ, ∑ k ∈ T, ({x' | x'.1 i = k}.indicator (μ n) x)
            ≤ ∑' x : FinSpace ι κ, μ n x := by
              refine ENNReal.tsum_le_tsum (fun x => ?_)
              by_cases hx : x.1 i ∈ T
              · rw [Finset.sum_eq_single (x.1 i)]
                · simp
                · intro k _ hk; simp [Ne.symm hk]
                · intro hnot; exact (hnot hx).elim
              · have : ∀ k ∈ T, ({x' : FinSpace ι κ | x'.1 i = k}.indicator (μ n) x) = 0 := by
                  intro k hk
                  have hne : x.1 i ≠ k := fun heq => hx (heq ▸ hk)
                  simp [hne]
                rw [Finset.sum_eq_zero this]; exact bot_le
          _ = 1 := PMF.tsum_coe (μ n)
      calc ∑ k ∈ T, ((μ n).toOuterMeasure {x | x.1 i = k}).toReal
          = (∑ k ∈ T, (μ n).toOuterMeasure {x | x.1 i = k}).toReal := by
            rw [ENNReal.toReal_sum]
            intro k _
            exact ne_top_of_le_ne_top ENNReal.one_ne_top (houter_le_one n _)
        _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hsum_enn
        _ = 1 := ENNReal.toReal_one
    exact le_of_tendsto (tendsto_finsetSum _ (fun k _ => hpMarg_lim i k))
      (Filter.Eventually.of_forall (fun t => hfin_le (φ t)))
  have hmarg_summable : ∀ i : ι, Summable (pMarg i) :=
    fun i => summable_of_sum_le (fun k => (hpMarg_mem i k).1) (hmarg_sum_le i)
  -- Tightness lower bound: for any ε > 0, there is M0 with ∑_{ω ∈ extBox M0} p ω ≥ 1 - ε.
  have hp_total_ge : ∀ ε > 0, ∃ M₀ : ℕ, 1 - ε ≤ ∑ ω ∈ extBox M₀, p ω := by
    intro ε hε
    let d := Fintype.card ι
    by_cases hd : d = 0
    · refine ⟨0, ?_⟩
      have hcard : IsEmpty ι := Fintype.card_eq_zero_iff.mp hd
      have hconst : ∀ ω M, pCyl ω M = pCyl ω 0 := by
        intro ω M
        refine tendsto_nhds_unique (hpCyl_lim ω M) ?_
        have heq_f : (fun k => Pcyl (φ k) ω 0) = (fun k => Pcyl (φ k) ω M) := by
          funext k; dsimp [Pcyl]; congr 2
          ext x; simp only [Set.mem_ofPred_eq, cylMatch]
          constructor <;> rintro ⟨_, h2⟩ <;> exact ⟨fun i => IsEmpty.elim hcard i, h2⟩
        rw [← heq_f]; exact hpCyl_lim ω 0
      have hp_eq : ∀ ω, p ω = pCyl ω 0 := by
        intro ω
        exact tendsto_nhds_unique (hp_lim ω) (by simpa [hconst ω] using tendsto_const_nhds)
      calc 1 - ε ≤ 1 := by linarith
        _ = ∑ ω ∈ extBox 0, pCyl ω 0 := (hsum_box 0).symm
        _ = ∑ ω ∈ extBox 0, p ω := by simp [hp_eq]
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      -- For each i : ι, pick R_i such that tail ∑_{k ∉ Icc (-R_i) R_i} pMarg i k < ε / d.
      have htail_i : ∀ i : ι, ∃ R : ℕ,
          ∀ M > R, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(R : ℤ)) (R : ℤ)),
            pMarg i k ≤ ε / d := by
        intro i
        have hs := hmarg_summable i
        have hbox_tend : Filter.Tendsto
            (fun R : ℕ => ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), pMarg i k)
            Filter.atTop (nhds (∑' k : ℤ, pMarg i k)) := by
          have hhs := hs.hasSum
          rw [HasSum] at hhs
          have hmono : Filter.Tendsto (fun R : ℕ => Finset.Icc (-(R : ℤ)) (R : ℤ))
              Filter.atTop Filter.atTop := by
            rw [Filter.tendsto_atTop_atTop]
            intro S
            refine ⟨S.sup (fun k => k.natAbs), fun R hR k hk => ?_⟩
            have h1 : k.natAbs ≤ R := (Finset.le_sup (f := fun z : ℤ => z.natAbs) hk).trans hR
            rw [Finset.mem_Icc]
            have : (k.natAbs : ℤ) = |k| := Int.natCast_natAbs k
            omega
          exact hhs.comp hmono
        rw [Metric.tendsto_atTop] at hbox_tend
        obtain ⟨R, hR⟩ := hbox_tend (ε / d) (div_pos hε hd_pos)
        refine ⟨R, fun M hM => ?_⟩
        have hsub : Finset.Icc (-(R : ℤ)) (R : ℤ) ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
          Finset.Icc_subset_Icc (by omega) (by omega)
        have hsum_eq := Finset.sum_sdiff hsub (f := pMarg i)
        have hle_tsum : ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), pMarg i k ≤ ∑' k : ℤ, pMarg i k :=
          hs.sum_le_tsum _ (fun k _ => (hpMarg_mem i k).1)
        have hclose := hR R le_rfl
        rw [Real.dist_eq, abs_lt] at hclose
        linarith
      choose R hR using htail_i
      let M₀ : ℕ := Finset.univ.sup R
      refine ⟨M₀, ?_⟩
      -- For every M > M₀, prove `∑ ω ∈ extBox M₀, pCyl ω M ≥ 1 - ε`.
      have hlower_M : ∀ M > M₀, 1 - ε ≤ ∑ ω ∈ extBox M₀, pCyl ω M := by
        intro M hM
        -- At finite n, any x either matches some ω ∈ extBox M₀ at level M,
        -- or has some coordinate i with M₀ < |x.1 i| ≤ M.
        have hfin_bound : ∀ n,
            1 - ∑ i : ι, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
              ((μ n).toOuterMeasure {x | x.1 i = k}).toReal
            ≤ ∑ ω ∈ extBox M₀, Pcyl n ω M := by
          intro n
          have hcov_enn : (1 : ℝ≥0∞) ≤
              (∑ ω ∈ extBox M₀, (μ n).toOuterMeasure {x | cylMatch M ω x}) +
              ∑ i : ι, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                (μ n).toOuterMeasure {x | x.1 i = k} := by
            rw [← PMF.tsum_coe (μ n)]
            simp only [PMF.toOuterMeasure_apply]
            have h1 : ∀ ω ∈ extBox M₀,
                ∑' x : FinSpace ι κ, ({x | cylMatch M ω x}.indicator (μ n) x) =
                ∑' x : FinSpace ι κ, ({x | cylMatch M ω x}.indicator (μ n) x) := fun _ _ => rfl
            rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
            have h2 : ∑ i : ι, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                ∑' x : FinSpace ι κ, ({x' | x'.1 i = k}.indicator (μ n) x) =
                ∑' x : FinSpace ι κ, ∑ i : ι,
                  ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                    ({x' | x'.1 i = k}.indicator (μ n) x) := by
              calc ∑ i : ι, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                    ∑' x : FinSpace ι κ, ({x' | x'.1 i = k}.indicator (μ n) x)
                  = ∑ i : ι, ∑' x : FinSpace ι κ,
                      ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                        ({x' | x'.1 i = k}.indicator (μ n) x) := by
                    congr 1; funext i
                    exact (Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)).symm
                _ = ∑' x : FinSpace ι κ, ∑ i : ι,
                      ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                        ({x' | x'.1 i = k}.indicator (μ n) x) :=
                    (Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)).symm
            rw [h2, ← ENNReal.tsum_add]
            refine ENNReal.tsum_le_tsum (fun x => ?_)
            by_cases hbad : ∃ i : ι, x.1 i ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ))
            · obtain ⟨i₀, hi₀⟩ := hbad
              calc μ n x
                  = ({x' | x'.1 i₀ = x.1 i₀}.indicator (μ n) x) := by simp
                _ ≤ ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                      ({x' | x'.1 i₀ = k}.indicator (μ n) x) :=
                    Finset.single_le_sum (f := fun k => ({x' | x'.1 i₀ = k}.indicator (μ n) x))
                      (fun _ _ => bot_le) hi₀
                _ ≤ ∑ i : ι, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                      ({x' | x'.1 i = k}.indicator (μ n) x) :=
                    Finset.single_le_sum
                      (f := fun i => ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                        ({x' | x'.1 i = k}.indicator (μ n) x))
                      (fun _ _ => bot_le) (Finset.mem_univ i₀)
                _ ≤ _ := le_add_self
            · push Not at hbad
              let ω : ExtSpace ι κ := (fun i =>
                if x.1 i < -(M₀ : ℤ) then ⊥
                else if (M₀ : ℤ) < x.1 i then ⊤
                else (x.1 i : EInt), x.2)
              have hω_box : ω ∈ extBox M₀ := by
                rw [mem_extBox_iff]; intro i
                dsimp [ω]
                split_ifs with h1 h2
                · trivial
                · trivial
                · change |x.1 i| ≤ (M₀ : ℤ); rw [abs_le]; omega
              have hω_match : cylMatch M ω x := by
                refine ⟨fun i => ?_, rfl⟩
                dsimp [ω]
                have hnot := hbad i
                simp only [Finset.mem_sdiff, Finset.mem_Icc, not_and] at hnot
                split_ifs with h1 h2
                · change x.1 i < -(M : ℤ)
                  by_contra hge
                  exact hnot (by omega) (by omega)
                · change (M : ℤ) < x.1 i
                  by_contra hle
                  exact hnot (by omega) (by omega)
                · rfl
              calc μ n x
                  = ({x' | cylMatch M ω x'}.indicator (μ n) x) := by simp [hω_match]
                _ ≤ ∑ ω' ∈ extBox M₀, ({x' | cylMatch M ω' x'}.indicator (μ n) x) :=
                    Finset.single_le_sum (f := fun ω' => ({x' | cylMatch M ω' x'}.indicator (μ n) x))
                      (fun _ _ => bot_le) hω_box
                _ ≤ _ := le_self_add
          have hfin_enn : ∀ s : Set (FinSpace ι κ), (μ n).toOuterMeasure s ≠ ⊤ := fun s =>
            ne_top_of_le_ne_top ENNReal.one_ne_top (houter_le_one n s)
          have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨
            ENNReal.sum_ne_top.mpr (fun _ _ => hfin_enn _),
            ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => hfin_enn _))⟩) hcov_enn
          rw [ENNReal.toReal_one, ENNReal.toReal_add
            (ENNReal.sum_ne_top.mpr (fun _ _ => hfin_enn _))
            (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => hfin_enn _))),
            ENNReal.toReal_sum (fun _ _ => hfin_enn _),
            ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => hfin_enn _))] at htoReal
          have hinner : ∑ i : ι, (∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
              (μ n).toOuterMeasure {x | x.1 i = k}).toReal =
              ∑ i : ι, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                ((μ n).toOuterMeasure {x | x.1 i = k}).toReal := by
            congr 1; funext i
            exact ENNReal.toReal_sum (fun _ _ => hfin_enn _)
          rw [hinner] at htoReal
          linarith
        -- Pass to the limit along φ k.
        have hlim_lhs : Filter.Tendsto (fun t =>
            1 - ∑ i : ι, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
              ((μ (φ t)).toOuterMeasure {x | x.1 i = k}).toReal)
            Filter.atTop
            (nhds (1 - ∑ i : ι, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
              pMarg i k)) :=
          tendsto_const_nhds.sub (tendsto_finsetSum _ (fun i _ =>
            tendsto_finsetSum _ (fun k _ => hpMarg_lim i k)))
        have hlim_rhs : Filter.Tendsto (fun t => ∑ ω ∈ extBox M₀, Pcyl (φ t) ω M)
            Filter.atTop (nhds (∑ ω ∈ extBox M₀, pCyl ω M)) :=
          tendsto_finsetSum _ (fun ω _ => hpCyl_lim ω M)
        have hlim_ineq := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
          (Filter.Eventually.of_forall (fun t => hfin_bound (φ t)))
        have herr_le : ∑ i : ι, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
            pMarg i k ≤ ε := by
          calc ∑ i : ι, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)), pMarg i k
              ≤ ∑ i : ι, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(R i : ℤ)) (R i : ℤ)), pMarg i k := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                have hRi : R i ≤ M₀ := Finset.le_sup (Finset.mem_univ i)
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.Icc_subset_Icc (by omega) (by omega)))
                  (fun k _ _ => (hpMarg_mem i k).1)
            _ ≤ ∑ _i : ι, (ε / d) := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                have hRi : R i ≤ M₀ := Finset.le_sup (Finset.mem_univ i)
                exact hR i M (lt_of_le_of_lt hRi hM)
            _ = d * (ε / d) := by simp [d]
            _ = ε := mul_div_cancel₀ ε hd_pos.ne'
        linarith
      -- Now let M → ∞ on the FINITE sum `extBox M₀`!
      have hlim_M : Filter.Tendsto (fun M => ∑ ω ∈ extBox M₀, pCyl ω M)
          Filter.atTop (nhds (∑ ω ∈ extBox M₀, p ω)) :=
        tendsto_finsetSum _ (fun ω _ => hp_lim ω)
      exact ge_of_tendsto hlim_M (Filter.eventually_atTop.mpr ⟨M₀ + 1, fun M hM => hlower_M M (by omega)⟩)
  -- Assemble the `PMF (ExtSpace ι κ)`.
  have hsum_enn_one : ∑' ω : ExtSpace ι κ, ENNReal.ofReal (p ω) = 1 := by
    have hp_summable : Summable p := summable_of_sum_le hp_nonneg hsum_le_one
    have hp_tsum_eq : ∑' ω : ExtSpace ι κ, p ω = 1 := by
      apply le_antisymm
      · exact Real.tsum_le_of_sum_le hp_nonneg hsum_le_one
      · refine le_of_forall_pos_le_add (fun ε hε => ?_)
        obtain ⟨M₀, hM₀⟩ := hp_total_ge ε hε
        have hle := hp_summable.sum_le_tsum (extBox M₀) (fun ω _ => hp_nonneg ω)
        linarith
    rw [← ENNReal.ofReal_tsum_of_nonneg hp_nonneg hp_summable, hp_tsum_eq, ENNReal.ofReal_one]
  let ν : PMF (ExtSpace ι κ) := ⟨fun ω => ENNReal.ofReal (p ω),
    hsum_enn_one ▸ CompleteLattice.summable.hasSum⟩
  have hν_toReal : ∀ ω, (ν ω).toReal = p ω := fun ω =>
    ENNReal.toReal_ofReal (hp_nonneg ω)
  refine ⟨φ, ν, pCyl, hφ_mono, ?_, ?_, ?_, ?_⟩
  · intro ω M
    simpa [hPcyl_eq] using hpCyl_lim ω M
  · intro ω
    simpa [hν_toReal] using hp_lim ω
  · intro ω M
    simpa [hν_toReal] using hp_le ω M
  · intro ω M₁ M₂ hM
    exact hpCyl_anti ω hM

/-- Support-approaching lemma: if `ν ω ≠ 0`, then for every radius `M`, infinitely many
indices `k` (in fact all sufficiently large `k`) satisfy `P_{φ k}(cylMatch M ω) > 0`,
hence there EXISTS an actual finite configuration `x` with `cylMatch M ω x` and `μ (φ k) x ≠ 0`. -/
lemma exists_finite_approx_of_mem_support {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (μ : ℕ → PMF (FinSpace ι κ)) (φ : ℕ → ℕ) (ν : PMF (ExtSpace ι κ))
    (pCyl : ExtSpace ι κ → ℕ → ℝ)
    (hlim : ∀ ω M, Filter.Tendsto
      (fun k => (∑' x, if cylMatch M ω x then (μ (φ k) x).toReal else 0))
      Filter.atTop (nhds (pCyl ω M)))
    (hle : ∀ ω M, (ν ω).toReal ≤ pCyl ω M)
    (ω : ExtSpace ι κ) (hpos : ν ω ≠ 0) (M : ℕ) :
    ∀ᶠ k in Filter.atTop, ∃ x : FinSpace ι κ, μ (φ k) x ≠ 0 ∧ cylMatch M ω x := by
  have hνpos : 0 < (ν ω).toReal := ENNReal.toReal_pos hpos (PMF.apply_ne_top ν ω)
  have hppos : 0 < pCyl ω M := lt_of_lt_of_le hνpos (hle ω M)
  have hev : ∀ᶠ k in Filter.atTop,
      0 < ∑' x, if cylMatch M ω x then (μ (φ k) x).toReal else 0 :=
    (hlim ω M).eventually (Ioi_mem_nhds hppos)
  filter_upwards [hev] with k hk
  by_contra hall
  push Not at hall
  have hzero : (fun x => if cylMatch M ω x then (μ (φ k) x).toReal else 0) = fun _ => 0 := by
    funext x
    by_cases hm : cylMatch M ω x
    · have h0 : μ (φ k) x = 0 := by_contra (fun hne => hall x hne hm)
      simp [hm, h0]
    · simp [hm]
  rw [hzero, tsum_zero] at hk
  exact lt_irrefl 0 hk

end PosetConvergence
