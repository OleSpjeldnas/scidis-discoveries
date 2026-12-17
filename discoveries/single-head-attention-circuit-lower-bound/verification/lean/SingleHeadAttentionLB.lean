import SingleHeadAttentionLB.Defs
import SingleHeadAttentionLB.BilinearRank
import SingleHeadAttentionLB.TaylorExtraction
import SingleHeadAttentionLB.AnalyticField
import SingleHeadAttentionLB.CircuitSpecialization
import SingleHeadAttentionLB.LogDerivStructure

namespace SingleHeadAttentionLB
open scoped Matrix

/-!
# Main Theorem: Exact Single-Head Rectangular Attention Circuit Lower Bound

Assembles Steps 1–5:
1. `CircuitSpecialization.exp_matMul_mem_specField`: for `N ≥ 4, m ≥ 5`, every `exp((ABᵀ)_{ij})`
   lies in `specField hN hm C hdef ⊂ Mω (2 * N' * m')`.
2. `LogDerivStructure.elementary_log_deriv_structure`: applied to `q = 1`, `v₀ = exp((ABᵀ)_{ij})`,
   `Q = (ABᵀ)_{ij}` over the gate tower `L_0 ⊆ ⋯ ⊆ L_t ⊂ MωBar (2 * N' * m')`, yielding that
   `(ABᵀ)_{ij}` is a `ℂ`-linear combination of `1` and the transcendental gate generators `gen k`.
3. Pull back along the injective embedding `Cω d →+* MωBar d`, evaluate at `packAB A B`, and take
   real parts to express `(ABᵀ)_{ij}` in the linear span of `1`, input coordinates, and gates of
   `specCircuit hN hm C`.
4. `TaylorExtraction.hasBilinearRank_of_gate_span`: extract `HasBilinearRank N' m' (2 * C.size)`.
5. `BilinearRank.hasBilinearRank_block_split` + `BilinearRank.rpow_omegaR_le_of_hasBilinearRank`:
   deduce `N ^ (omegaR a) ≤ 54 * C.size`, hence `N ^ (omegaR a - ε) ≤ C.size` for `N ≥ N₀(a, ε)`.
-/

section Assembly

/-- Recursive tower of algebraically closed subfields `L 0 ⊆ L 1 ⊆ ⋯ ⊆ L t` inside `MωBar d`. -/
noncomputable def gateTower {d t : ℕ} (g : Fin t → MωBar d) :
    (k : ℕ) → k ≤ t → Subfield (MωBar d)
  | 0, _ =>
    algClosureSubfield (Subfield.closure
      (Set.range (algebraMap ℂ (MωBar d)) ∪
       Set.range (fun i : Fin d => algebraMap (Mω d) (MωBar d) (algebraMap (Cω d) (Mω d) (Cω.coord i)))))
  | k + 1, hk =>
    algClosureSubfield (Subfield.closure
      ((gateTower g k (Nat.le_of_succ_le hk) : Set (MωBar d)) ∪ {g ⟨k, hk⟩}))

lemma gateTower_mono {d t : ℕ} (g : Fin t → MωBar d) :
    ∀ {k₁ k₂ : ℕ} (h₁₂ : k₁ ≤ k₂) (h₂ : k₂ ≤ t),
      gateTower g k₁ (le_trans h₁₂ h₂) ≤ gateTower g k₂ h₂ := by
  intro k₁ k₂ h₁₂
  induction h₁₂ with
  | refl => intro _; exact le_rfl
  | step _ ih =>
    intro h₂ x hx
    have hx' := ih (Nat.le_of_succ_le h₂) hx
    change x ∈ algClosureSubfield (Subfield.closure ((gateTower g _ _ : Set (MωBar d)) ∪ _))
    exact mem_algClosureSubfield_iff.mpr
      (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure (Or.inl hx')⟩ : Subfield.closure _))

lemma mem_gateTower_of_lt {d t : ℕ} (g : Fin t → MωBar d)
    {k : ℕ} (hk : k ≤ t) {j : Fin t} (hj : j.1 < k) :
    g j ∈ gateTower g k hk := by
  have h1 : g j ∈ gateTower g (j.1 + 1) j.2 := by
    change g j ∈ algClosureSubfield (Subfield.closure (_ ∪ {g ⟨j.1, j.2⟩}))
    exact mem_algClosureSubfield_iff.mpr
      (isAlgebraic_algebraMap (⟨g j, Subfield.subset_closure (Or.inr rfl)⟩ : Subfield.closure _))
  exact gateTower_mono g hj hk h1

lemma barDeriv_ιC {d : ℕ} (i : Fin d) (f : Cω d) :
    barDeriv i (algebraMap (Mω d) (MωBar d) (algebraMap (Cω d) (Mω d) f)) =
      algebraMap (Mω d) (MωBar d) (algebraMap (Cω d) (Mω d) (Cω.partialDeriv i f)) := by
  unfold barDeriv
  rw [algExtDeriv_algebraMap, fracDeriv_algebraMap]

/-- Specialized operand in `Cω (2 * N' * m')` obtained by pulling back `opFull` along `zeroCV`. -/
noncomputable def opSpec {N m : ℕ} (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) {k : ℕ} (hk : k ≤ C.size)
    (u : Operand (N * m + (m * m + (m * m + m * m))) k) :
    Cω ((N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)) :=
  Cω.pullback (zeroCV (N := N) (m := m)) analyticOnNhd_zeroCV (opFull hN hm C hdef hk u)

lemma opSpec_eval {N m : ℕ} (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) {k : ℕ} (hk : k ≤ C.size)
    (u : Operand (N * m + (m * m + (m * m + m * m))) k)
    (x : Fin ((N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)) → ℝ) :
    opSpec hN hm C hdef hk u x =
      (ArithCircuit.evalOp (fullEmbed hN hm (zeroCV x))
        (C.evalPrefix (fullEmbed hN hm (zeroCV x)) k hk) u : ℂ) := by
  change (opFull hN hm C hdef hk u) (zeroCV x) = _
  exact opFull_apply hN hm C hdef hk u (zeroCV x)

lemma gateSpec_eval {N m : ℕ} (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) (k : Fin C.size)
    (x : Fin ((N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)) → ℝ) :
    gateSpec hN hm C hdef k x =
      (C.evalPrefix (fullEmbed hN hm (zeroCV x)) C.size le_rfl k : ℂ) := rfl

lemma opSpec_apply {N m : ℕ} (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) {k : ℕ} (hk : k ≤ C.size)
    (u : Operand (N * m + (m * m + (m * m + m * m))) k)
    (A B : Matrix (Fin (N / 2)) (Fin ((m - 1) / 2)) ℝ) :
    opSpec hN hm C hdef hk u (packAB A B) =
      (ArithCircuit.evalOp (packAB A B)
        ((specCircuit hN hm C).evalPrefix (packAB A B) k hk) (specOp hN hm u) : ℂ) := by
  rw [opSpec_eval, fullEmbed_zeroCV]
  congr 1
  rw [evalOp_specOp]
  congr 1
  funext j
  exact (specCircuit_evalPrefix hN hm C A B k hk j).symm

lemma gateSpec_apply {N m : ℕ} (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) (k : Fin C.size)
    (A B : Matrix (Fin (N / 2)) (Fin ((m - 1) / 2)) ℝ) :
    gateSpec hN hm C hdef k (packAB A B) =
      ((specCircuit hN hm C).evalPrefix (packAB A B) C.size le_rfl k : ℂ) := by
  rw [gateSpec_eval, fullEmbed_zeroCV]
  congr 1
  exact (specCircuit_evalPrefix hN hm C A B C.size le_rfl k).symm

/-- Every `opSpec u` maps into `gateTower g k hk`. -/
lemma opSpec_mem_gateTower {N m : ℕ} (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) {k : ℕ} (hk : k ≤ C.size)
    (u : Operand (N * m + (m * m + (m * m + m * m))) k) :
    let d := (N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)
    let ιC : Cω d →+* MωBar d := (algebraMap (Mω d) (MωBar d)).comp (algebraMap (Cω d) (Mω d))
    let g : Fin C.size → MωBar d := fun j => ιC (gateSpec hN hm C hdef j)
    ιC (opSpec hN hm C hdef hk u) ∈ gateTower g k hk := by
  intro d ιC g
  have h0 : ∀ x, x ∈ gateTower g 0 (Nat.zero_le _) → x ∈ gateTower g k hk :=
    fun x hx => gateTower_mono g (Nat.zero_le k) hk hx
  cases u with
  | const c =>
    apply h0
    have hconst : opSpec hN hm C hdef hk (.const c) = algebraMap ℂ (Cω d) (c : ℂ) := by
      ext x; rfl
    rw [hconst]
    have hι : ιC (algebraMap ℂ (Cω d) (c : ℂ)) = algebraMap ℂ (MωBar d) (c : ℂ) := rfl
    rw [hι]
    exact mem_algClosureSubfield_iff.mpr
      (isAlgebraic_algebraMap (⟨algebraMap ℂ (MωBar d) (c : ℂ),
        Subfield.subset_closure (Or.inl ⟨(c : ℂ), rfl⟩)⟩ : Subfield.closure _))
  | wire j =>
    have hwire : opSpec hN hm C hdef hk (.wire j) = gateSpec hN hm C hdef ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
      ext x; rfl
    rw [hwire]
    exact mem_gateTower_of_lt g hk j.2
  | inp idx =>
    apply h0
    have h01c : opSpec hN hm C hdef hk (.inp idx) = 0 ∨
        opSpec hN hm C hdef hk (.inp idx) = 1 ∨
        ∃ r : Fin d, opSpec hN hm C hdef hk (.inp idx) = Cω.coord r := by
      have heval : ∀ x, opSpec hN hm C hdef hk (.inp idx) x = (fullEmbed hN hm (zeroCV x) idx : ℂ) := by
        intro x; rw [opSpec_eval]; rfl
      cases h1 : finSumFinEquiv.symm idx with
      | inl p =>
        by_cases hi : p.1 / m < N / 2
        · by_cases hq : p.1 % m < (m - 1) / 2
          · right; right
            refine ⟨finSumFinEquiv (.inl (finProdFinEquiv (⟨p.1 / m, hi⟩, ⟨p.1 % m, hq⟩))), ?_⟩
            ext x; rw [heval]
            simp [fullEmbed, packAttention, h1, embedX, hi, hq, unpackA, unpackAB, zeroCV,
              Cω.coord, Cω.ofReal]
          · left; ext x; rw [heval]
            simp [fullEmbed, packAttention, h1, embedX, hi, hq]
        · by_cases hi2 : p.1 / m < 2 * (N / 2)
          · by_cases hq1 : (m - 1) / 2 ≤ p.1 % m ∧ p.1 % m < 2 * ((m - 1) / 2)
            · right; right
              refine ⟨finSumFinEquiv (.inr (finProdFinEquiv (⟨p.1 / m - N / 2, by omega⟩, ⟨p.1 % m - (m - 1) / 2, by omega⟩))), ?_⟩
              ext x; rw [heval]
              simp [fullEmbed, packAttention, h1, embedX, hi, hi2, hq1, unpackB, unpackAB,
                zeroCV, Cω.coord, Cω.ofReal]
            · left; ext x; rw [heval]
              have huc : ∀ j, unpackC (zeroCV x) j = 0 := fun j => by
                simp only [unpackC, zeroCV, Equiv.symm_apply_apply]
              simp [fullEmbed, packAttention, h1, embedX, hi, hi2, hq1, huc]
          · left; ext x; rw [heval]
            simp [fullEmbed, packAttention, h1, embedX, hi, hi2]
      | inr idx1 =>
        cases h2 : finSumFinEquiv.symm idx1 with
        | inl p =>
          by_cases hcond : p.1 / m < (m - 1) / 2 ∧ p.1 / m = p.1 % m
          · right; left; ext x; rw [heval]
            simp [fullEmbed, packAttention, h1, h2, embedQ, hcond]; omega
          · left; ext x; rw [heval]
            simp [fullEmbed, packAttention, h1, h2, embedQ, hcond]
        | inr idx2 =>
          cases h3 : finSumFinEquiv.symm idx2 with
          | inl p =>
            by_cases hcond : (m - 1) / 2 ≤ p.1 / m ∧ p.1 / m < 2 * ((m - 1) / 2) ∧
                p.1 / m - (m - 1) / 2 = p.1 % m
            · right; left; ext x; rw [heval]
              simp [fullEmbed, packAttention, h1, h2, h3, embedK, hcond]
            · left; ext x; rw [heval]
              simp [fullEmbed, packAttention, h1, h2, h3, embedK, hcond]
          | inr p =>
            left; ext x; rw [heval]
            simp [fullEmbed, packAttention, h1, h2, h3, embedV, unpackV, zeroCV]
    rcases h01c with hzero | hone | ⟨r, hr⟩
    · rw [hzero, map_zero]; exact (gateTower g 0 (Nat.zero_le _)).zero_mem
    · rw [hone, map_one]; exact (gateTower g 0 (Nat.zero_le _)).one_mem
    · rw [hr]
      exact mem_algClosureSubfield_iff.mpr
        (isAlgebraic_algebraMap (⟨ιC (Cω.coord r),
          Subfield.subset_closure (Or.inr ⟨r, rfl⟩)⟩ : Subfield.closure _))

/-- Main bilinear rank extraction for `N ≥ 4, m ≥ 5`: every `DefinedEverywhere` `ExpLogCircuit`
computing `singleHeadAttention N m` satisfies `HasBilinearRank (N / 2) ((m - 1) / 2) (2 * C.size)`. -/
theorem hasBilinearRank_of_attentionComputes {N m : ℕ} (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) (hcomp : AttentionComputes N m C) :
    HasBilinearRank (N / 2) ((m - 1) / 2) (2 * C.size) := by
  let N' := N / 2
  let m' := (m - 1) / 2
  let d := N' * m' + N' * m'
  let ιC : Cω d →+* MωBar d := (algebraMap (Mω d) (MωBar d)).comp (algebraMap (Cω d) (Mω d))
  have hιC_inj : Function.Injective ιC :=
    (algebraMap (Mω d) (MωBar d)).injective.comp (IsFractionRing.injective (Cω d) (Mω d))
  have hbar_ιC : ∀ (i : Fin d) (f : Cω d), barDeriv i (ιC f) = ιC (Cω.partialDeriv i f) :=
    fun i f => barDeriv_ιC i f
  have hιC_alg : ∀ (c : ℂ), ιC (algebraMap ℂ (Cω d) c) = algebraMap ℂ (MωBar d) c :=
    fun _ => rfl
  let gC : Fin C.size → Cω d := fun k => gateSpec hN hm C hdef k
  let genC : Fin C.size → Cω d := fun k =>
    match C.gates k with
    | .exp u => opSpec hN hm C hdef (Nat.le_of_lt k.2) u
    | .log _ => gateSpec hN hm C hdef k
    | _ => 0
  let g : Fin C.size → MωBar d := fun k => ιC (gC k)
  let gen : Fin C.size → MωBar d := fun k => ιC (genC k)
  let L : Fin (C.size + 1) → Subfield (MωBar d) := fun k => gateTower g k.1 (Nat.le_of_lt_succ k.2)
  have hL0 : L 0 = algClosureSubfield (Subfield.closure
      (Set.range (algebraMap ℂ (MωBar d)) ∪
       Set.range (fun i : Fin d => algebraMap (Mω d) (MωBar d) (algebraMap (Cω d) (Mω d) (Cω.coord i))))) := rfl
  have hLstep : ∀ k : Fin C.size,
      L k.succ = algClosureSubfield (Subfield.closure ((L k.castSucc : Set (MωBar d)) ∪ {g k})) := fun k => rfl
  -- Verify hgate for each gate k : Fin C.size
  have hgate : ∀ k : Fin C.size,
      (g k ∈ L k.castSucc ∧ gen k = 0) ∨
      (gen k ∈ L k.castSucc ∧ g k ≠ 0 ∧ ∀ i : Fin d, barDeriv i (g k) = barDeriv i (gen k) * g k) ∨
      (gen k = g k ∧ ∃ w ∈ L k.castSucc, w ≠ 0 ∧ ∀ i : Fin d, barDeriv i (g k) = barDeriv i w / w) := by
    intro k
    have hg_eval : ∀ x : Fin d → ℝ,
        gC k x =
          match C.gates k with
          | .add u v => opSpec hN hm C hdef (Nat.le_of_lt k.2) u x + opSpec hN hm C hdef (Nat.le_of_lt k.2) v x
          | .sub u v => opSpec hN hm C hdef (Nat.le_of_lt k.2) u x - opSpec hN hm C hdef (Nat.le_of_lt k.2) v x
          | .mul u v => opSpec hN hm C hdef (Nat.le_of_lt k.2) u x * opSpec hN hm C hdef (Nat.le_of_lt k.2) v x
          | .div u v => opSpec hN hm C hdef (Nat.le_of_lt k.2) u x / opSpec hN hm C hdef (Nat.le_of_lt k.2) v x
          | .exp u => Complex.exp (opSpec hN hm C hdef (Nat.le_of_lt k.2) u x)
          | .log u => (Real.log (ArithCircuit.evalOp (fullEmbed hN hm (zeroCV x))
              (C.evalPrefix (fullEmbed hN hm (zeroCV x)) k.1 (Nat.le_of_lt k.2)) u) : ℂ) := by
      intro x
      change (C.evalPrefix (fullEmbed hN hm (zeroCV x)) C.size le_rfl k : ℂ) = _
      have hpre := evalPrefix_mono C (fullEmbed hN hm (zeroCV x)) (Nat.succ_le_of_lt k.2) le_rfl ⟨k.1, Nat.lt_succ_self k.1⟩
      rw [← hpre]
      simp only [ExpLogCircuit.evalPrefix, lt_irrefl, ↓reduceDIte]
      cases C.gates k <;> simp [opSpec_eval, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_exp]
    cases hgk : C.gates k with
    | add u v =>
      left
      refine ⟨?_, by simp [gen, genC, hgk]⟩
      have heq : gC k = opSpec hN hm C hdef (Nat.le_of_lt k.2) u + opSpec hN hm C hdef (Nat.le_of_lt k.2) v := by
        ext x; simpa [hgk] using hg_eval x
      change ιC (gC k) ∈ gateTower g k.1 (Nat.le_of_lt k.2)
      rw [heq, map_add]
      exact (gateTower g k.1 (Nat.le_of_lt k.2)).add_mem
        (opSpec_mem_gateTower hN hm C hdef (Nat.le_of_lt k.2) u)
        (opSpec_mem_gateTower hN hm C hdef (Nat.le_of_lt k.2) v)
    | sub u v =>
      left
      refine ⟨?_, by simp [gen, genC, hgk]⟩
      have heq : gC k = opSpec hN hm C hdef (Nat.le_of_lt k.2) u - opSpec hN hm C hdef (Nat.le_of_lt k.2) v := by
        ext x; simpa [hgk] using hg_eval x
      change ιC (gC k) ∈ gateTower g k.1 (Nat.le_of_lt k.2)
      rw [heq, map_sub]
      exact (gateTower g k.1 (Nat.le_of_lt k.2)).sub_mem
        (opSpec_mem_gateTower hN hm C hdef (Nat.le_of_lt k.2) u)
        (opSpec_mem_gateTower hN hm C hdef (Nat.le_of_lt k.2) v)
    | mul u v =>
      left
      refine ⟨?_, by simp [gen, genC, hgk]⟩
      have heq : gC k = opSpec hN hm C hdef (Nat.le_of_lt k.2) u * opSpec hN hm C hdef (Nat.le_of_lt k.2) v := by
        ext x; simpa [hgk] using hg_eval x
      change ιC (gC k) ∈ gateTower g k.1 (Nat.le_of_lt k.2)
      rw [heq, map_mul]
      exact (gateTower g k.1 (Nat.le_of_lt k.2)).mul_mem
        (opSpec_mem_gateTower hN hm C hdef (Nat.le_of_lt k.2) u)
        (opSpec_mem_gateTower hN hm C hdef (Nat.le_of_lt k.2) v)
    | div u v =>
      left
      refine ⟨?_, by simp [gen, genC, hgk]⟩
      have hv_ne_pt : ∀ x : Fin d → ℝ, opSpec hN hm C hdef (Nat.le_of_lt k.2) v x ≠ 0 := by
        intro x
        rw [opSpec_eval]
        have hd := hdef (fullEmbed hN hm (zeroCV x)) k
        rw [hgk] at hd
        exact Complex.ofReal_ne_zero.mpr hd
      have hmul : gC k * opSpec hN hm C hdef (Nat.le_of_lt k.2) v =
          opSpec hN hm C hdef (Nat.le_of_lt k.2) u := by
        ext x
        simp only [Cω.mul_apply]
        have hval := hg_eval x
        rw [hgk] at hval
        rw [hval]
        exact div_mul_cancel₀ _ (hv_ne_pt x)
      have hv_ne : ιC (opSpec hN hm C hdef (Nat.le_of_lt k.2) v) ≠ 0 := by
        intro h0
        have h0' : opSpec hN hm C hdef (Nat.le_of_lt k.2) v = 0 := hιC_inj (by simpa using h0)
        exact hv_ne_pt 0 (congrArg (fun f : Cω d => f 0) h0')
      have hdiv : ιC (gC k) = ιC (opSpec hN hm C hdef (Nat.le_of_lt k.2) u) /
          ιC (opSpec hN hm C hdef (Nat.le_of_lt k.2) v) := by
        rw [eq_div_iff hv_ne, ← map_mul, hmul]
      change ιC (gC k) ∈ gateTower g k.1 (Nat.le_of_lt k.2)
      rw [hdiv]
      exact (gateTower g k.1 (Nat.le_of_lt k.2)).div_mem
        (opSpec_mem_gateTower hN hm C hdef (Nat.le_of_lt k.2) u)
        (opSpec_mem_gateTower hN hm C hdef (Nat.le_of_lt k.2) v)
    | exp u =>
      right; left
      have hgen_eq : genC k = opSpec hN hm C hdef (Nat.le_of_lt k.2) u := by simp [genC, hgk]
      have hg_eq : gC k = Cω.cexp (genC k) := by
        ext x; rw [hgen_eq]; simpa [hgk, Cω.cexp] using hg_eval x
      refine ⟨?_, ?_, ?_⟩
      · change ιC (genC k) ∈ gateTower g k.1 (Nat.le_of_lt k.2)
        rw [hgen_eq]
        exact opSpec_mem_gateTower hN hm C hdef (Nat.le_of_lt k.2) u
      · intro h0
        have h0' : gC k = 0 := hιC_inj (by simpa [g] using h0)
        have hval := congrArg (fun f : Cω d => f 0) h0'
        rw [hg_eq] at hval
        exact Complex.exp_ne_zero _ hval
      · intro i
        simp only [g, gen, hbar_ιC, hg_eq, Cω.partialDeriv_cexp, map_mul]
    | log u =>
      right; right
      have hgen_eq : gen k = g k := by simp [gen, genC, g, gC, hgk]
      refine ⟨hgen_eq, ιC (opSpec hN hm C hdef (Nat.le_of_lt k.2) u),
        opSpec_mem_gateTower hN hm C hdef (Nat.le_of_lt k.2) u, ?_, ?_⟩
      · intro h0
        have h0' : opSpec hN hm C hdef (Nat.le_of_lt k.2) u = 0 := hιC_inj (by simpa using h0)
        have hval := congrArg (fun f : Cω d => f 0) h0'
        rw [opSpec_eval] at hval
        have hd := hdef (fullEmbed hN hm (zeroCV 0)) k
        rw [hgk] at hd
        exact hd.ne' (Complex.ofReal_eq_zero.mp hval)
      · intro i
        have hu_pos : ∀ x : Fin d → ℝ,
            0 < ArithCircuit.evalOp (fullEmbed hN hm (zeroCV x))
              (C.evalPrefix (fullEmbed hN hm (zeroCV x)) k.1 (Nat.le_of_lt k.2)) u := by
          intro x
          have hd := hdef (fullEmbed hN hm (zeroCV x)) k
          rw [hgk] at hd
          exact hd
        have hmul_deriv : Cω.partialDeriv i (gC k) * opSpec hN hm C hdef (Nat.le_of_lt k.2) u =
            Cω.partialDeriv i (opSpec hN hm C hdef (Nat.le_of_lt k.2) u) := by
          ext x
          simp only [Cω.mul_apply, Cω.partialDeriv_apply]
          -- Compute fderiv of log(u(x)) using chain rule on ℝ, then lift to ℂ
          let fR : (Fin d → ℝ) → ℝ := fun y =>
            ArithCircuit.evalOp (fullEmbed hN hm (zeroCV y))
              (C.evalPrefix (fullEmbed hN hm (zeroCV y)) k.1 (Nat.le_of_lt k.2)) u
          have hfR_eq : (opSpec hN hm C hdef (Nat.le_of_lt k.2) u).toFun = fun y => (fR y : ℂ) := by
            funext y; exact opSpec_eval hN hm C hdef (Nat.le_of_lt k.2) u y
          have hgR_eq : (gC k).toFun = fun y => (Real.log (fR y) : ℂ) := by
            funext y; simpa [hgk, fR] using hg_eval y
          have hfR_diff : DifferentiableAt ℝ fR x := by
            have h1 := ((opSpec hN hm C hdef (Nat.le_of_lt k.2) u).analytic x (Set.mem_univ x)).differentiableAt
            have h2 := Complex.reCLM.differentiableAt.comp x h1
            have h3 : (⇑Complex.reCLM ∘ (opSpec hN hm C hdef (Nat.le_of_lt k.2) u).toFun) = fR := by
              funext y
              change Complex.reCLM ((opSpec hN hm C hdef (Nat.le_of_lt k.2) u).toFun y) = fR y
              rw [hfR_eq]; simp
            rwa [h3] at h2
          have hf_fd : HasFDerivAt (opSpec hN hm C hdef (Nat.le_of_lt k.2) u).toFun
              (Complex.ofRealCLM.comp (fderiv ℝ fR x)) x := by
            rw [hfR_eq]
            exact Complex.ofRealCLM.hasFDerivAt.comp x hfR_diff.hasFDerivAt
          have hlog_fd : HasFDerivAt (Real.log ∘ fR)
              (((fR x)⁻¹) • fderiv ℝ fR x) x :=
            (Real.hasDerivAt_log (hu_pos x).ne').comp_hasFDerivAt x hfR_diff.hasFDerivAt
          have hg_fd : HasFDerivAt (gC k).toFun
              (Complex.ofRealCLM.comp (((fR x)⁻¹) • fderiv ℝ fR x)) x := by
            rw [hgR_eq]
            exact Complex.ofRealCLM.hasFDerivAt.comp x hlog_fd
          rw [hg_fd.fderiv, hf_fd.fderiv]
          simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
            Complex.ofRealCLM_apply, smul_eq_mul]
          have hu_val : opSpec hN hm C hdef (Nat.le_of_lt k.2) u x = (fR x : ℂ) := by
            change (opSpec hN hm C hdef (Nat.le_of_lt k.2) u).toFun x = _; rw [hfR_eq]
          rw [hu_val, Complex.ofReal_mul, Complex.ofReal_inv]
          have hne : (fR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hu_pos x).ne'
          field_simp [hne]
        have hu_ne : ιC (opSpec hN hm C hdef (Nat.le_of_lt k.2) u) ≠ 0 := by
          intro h0
          have h0' : opSpec hN hm C hdef (Nat.le_of_lt k.2) u = 0 := hιC_inj (by simpa using h0)
          have hval := congrArg (fun f : Cω d => f 0) h0'
          rw [opSpec_eval] at hval
          exact (hu_pos 0).ne' (Complex.ofReal_eq_zero.mp hval)
        simp only [g, hbar_ιC]
        rw [eq_div_iff hu_ne, ← map_mul, hmul_deriv]
  -- Every element of specField maps into L ⟨C.size, Nat.lt_succ_self _⟩
  have hspec_sub : ∀ x ∈ specField hN hm C hdef,
      algebraMap (Mω d) (MωBar d) x ∈ L ⟨C.size, Nat.lt_succ_self C.size⟩ := by
    intro x hx
    refine Subfield.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ hx
    · rintro y ((⟨c, rfl⟩ | ⟨idx, rfl⟩) | ⟨k, rfl⟩)
      · exact gateTower_mono g (Nat.zero_le _) le_rfl (mem_algClosureSubfield_iff.mpr
          (isAlgebraic_algebraMap (⟨algebraMap ℂ (MωBar d) c,
            Subfield.subset_closure (Or.inl ⟨c, rfl⟩)⟩ : Subfield.closure _)))
      · exact gateTower_mono g (Nat.zero_le _) le_rfl (mem_algClosureSubfield_iff.mpr
          (isAlgebraic_algebraMap (⟨ιC (Cω.coord idx),
            Subfield.subset_closure (Or.inr ⟨idx, rfl⟩)⟩ : Subfield.closure _)))
      · exact mem_gateTower_of_lt g le_rfl k.2
    · rw [map_one]; exact (L _).one_mem
    · intro a b _ _ ha hb; rw [map_add]; exact (L _).add_mem ha hb
    · intro a _ ha; rw [map_neg]; exact (L _).neg_mem ha
    · intro a _ ha; rw [map_inv₀]; exact (L _).inv_mem ha
    · intro a b _ _ ha hb; rw [map_mul]; exact (L _).mul_mem ha hb
  -- Now apply hasBilinearRank_of_gate_span to specCircuit hN hm C
  refine hasBilinearRank_of_gate_span (specCircuit hN hm C)
    (specCircuit_definedEverywhere hN hm C hdef) fun i j => ?_
  let ab : Cω d := ∑ q : Fin m',
    Cω.coord (finSumFinEquiv (.inl (finProdFinEquiv (i, q)))) *
    Cω.coord (finSumFinEquiv (.inr (finProdFinEquiv (j, q))))
  have hab_mem : ιC ab ∈ L ⟨C.size, Nat.lt_succ_self C.size⟩ := by
    rw [map_sum]
    refine (L _).sum_mem fun q _ => ?_
    rw [map_mul]
    refine (L _).mul_mem ?_ ?_
    · exact gateTower_mono g (Nat.zero_le _) le_rfl (mem_algClosureSubfield_iff.mpr
        (isAlgebraic_algebraMap (⟨ιC (Cω.coord _), Subfield.subset_closure (Or.inr ⟨_, rfl⟩)⟩ : Subfield.closure _)))
    · exact gateTower_mono g (Nat.zero_le _) le_rfl (mem_algClosureSubfield_iff.mpr
        (isAlgebraic_algebraMap (⟨ιC (Cω.coord _), Subfield.subset_closure (Or.inr ⟨_, rfl⟩)⟩ : Subfield.closure _)))
  have hexp_mem : ιC (Cω.cexp ab) ∈ L ⟨C.size, Nat.lt_succ_self C.size⟩ :=
    hspec_sub _ (exp_matMul_mem_specField hN hm C hdef hcomp i j)
  have hexp_ne : ιC (Cω.cexp ab) ≠ 0 := by
    intro h0
    have h0' : Cω.cexp ab = 0 := hιC_inj (by simpa using h0)
    exact Complex.exp_ne_zero _ (congrArg (fun f : Cω d => f 0) h0')
  have hlogderiv : ∀ r : Fin d,
      ∑ _ : Fin 1, algebraMap ℂ (MωBar d) (1 : ℂ) * (barDeriv r (ιC (Cω.cexp ab)) / ιC (Cω.cexp ab)) =
        barDeriv r (ιC ab) := by
    intro r
    simp only [Finset.univ_unique, Finset.sum_singleton, map_one, one_mul, hbar_ιC,
      Cω.partialDeriv_cexp, map_mul]
    exact mul_div_cancel_right₀ _ hexp_ne
  obtain ⟨c₀, α, hα⟩ := elementary_log_deriv_structure g gen L hL0 hLstep hgate
    C.size le_rfl (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => ιC (Cω.cexp ab)) (ιC ab)
    (fun _ => hexp_mem) (fun _ => hexp_ne) hab_mem hlogderiv
    ⟨algebraMap (Cω d) (Mω d) ab, rfl⟩
    (fun r => ⟨algebraMap (Cω d) (Mω d) (genC r), rfl⟩)
  -- Pull the identity back from MωBar d to Cω d via injectivity of ιC
  have hab_Cω : ab = algebraMap ℂ (Cω d) c₀ + ∑ k : Fin C.size, algebraMap ℂ (Cω d) (α k) * genC k := by
    apply hιC_inj
    have hrhs : ιC (algebraMap ℂ (Cω d) c₀ + ∑ k : Fin C.size, algebraMap ℂ (Cω d) (α k) * genC k) =
        algebraMap ℂ (MωBar d) c₀ + ∑ k : Fin C.size, algebraMap ℂ (MωBar d) (α k) * gen k := by
      rw [map_add, hιC_alg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, hιC_alg]
    rw [hrhs]
    exact hα
  -- Each genC k is either 0, a constant, a coordinate, or a gate of specCircuit; collect coefficients!
  let cTerm : Fin C.size → ℝ := fun k =>
    match C.gates k with
    | .exp u =>
      match specOp hN hm u with
      | .const c => (α k).re * c
      | _ => 0
    | _ => 0
  let aTerm : Fin C.size → Fin d → ℝ := fun k idx =>
    match C.gates k with
    | .exp u =>
      match specOp hN hm u with
      | .inp idx' => if idx' = idx then (α k).re else 0
      | _ => 0
    | _ => 0
  let wTerm : Fin C.size → Fin C.size → ℝ := fun k j' =>
    match C.gates k with
    | .exp u =>
      match specOp hN hm u with
      | .wire w => if w.1 = j'.1 then (α k).re else 0
      | _ => 0
    | .log _ => if k = j' then (α k).re else 0
    | _ => 0
  refine ⟨c₀.re + ∑ k : Fin C.size, cTerm k,
    fun idx => ∑ k : Fin C.size, aTerm k idx,
    fun j' => ∑ k : Fin C.size, wTerm k j',
    fun A B => ?_⟩
  -- Evaluate hab_Cω at packAB A B and take .re
  have hpt := congrArg (fun f : Cω d => (f (packAB A B)).re) hab_Cω
  have hab_re : (ab (packAB A B)).re = (A * Bᵀ) i j := by
    have happly : ∀ (s : Finset (Fin m')) (f : Fin m' → Cω d), (∑ q ∈ s, f q) (packAB A B) =
        ∑ q ∈ s, f q (packAB A B) := by
      intro s f; classical induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    simp only [ab, happly, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Cω.mul_apply, Cω.coord, Cω.ofReal, packAB, Equiv.symm_apply_apply,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hrhs_re : ((algebraMap ℂ (Cω d) c₀ + ∑ k : Fin C.size, algebraMap ℂ (Cω d) (α k) * genC k)
      (packAB A B)).re =
      c₀.re + ∑ k : Fin C.size, (α k).re * (genC k (packAB A B)).re := by
    have happly : ∀ (s : Finset (Fin C.size)) (f : Fin C.size → Cω d), (∑ k ∈ s, f k) (packAB A B) =
        ∑ k ∈ s, f k (packAB A B) := by
      intro s f; classical induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    simp only [Cω.add_apply, Cω.algebraMap_apply, happly, Complex.add_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have him : (genC k (packAB A B)).im = 0 := by
      simp only [genC]
      cases C.gates k with
      | exp u => rw [opSpec_apply]; simp
      | log u => rw [gateSpec_apply]; simp
      | _ => simp
    simp [Cω.mul_apply, Cω.algebraMap_apply, Complex.mul_re, him]
  rw [hab_re, hrhs_re] at hpt
  rw [hpt]
  -- Show each term (α k).re * (genC k (packAB A B)).re equals cTerm k + ∑ idx, aTerm k idx * packAB + ∑ j', wTerm k j' * evalPrefix j'
  have hterm : ∀ k : Fin C.size,
      (α k).re * (genC k (packAB A B)).re =
        cTerm k + (∑ idx : Fin d, aTerm k idx * packAB A B idx) +
          (∑ j' : Fin C.size, wTerm k j' * (specCircuit hN hm C).evalPrefix (packAB A B) C.size le_rfl j') := by
    intro k
    cases hgk : C.gates k with
    | add _ _ => simp [genC, cTerm, aTerm, wTerm, hgk]
    | sub _ _ => simp [genC, cTerm, aTerm, wTerm, hgk]
    | mul _ _ => simp [genC, cTerm, aTerm, wTerm, hgk]
    | div _ _ => simp [genC, cTerm, aTerm, wTerm, hgk]
    | log u =>
      simp only [genC, cTerm, aTerm, wTerm, hgk, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        gateSpec_apply, Complex.ofReal_re]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j' _ hj'; simp [Ne.symm hj']
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    | exp u =>
      simp only [genC, cTerm, aTerm, wTerm, hgk, opSpec_apply, Complex.ofReal_re]
      cases hso : specOp hN hm u with
      | const c => simp [ArithCircuit.evalOp]
      | inp idx' =>
        simp only [ArithCircuit.evalOp, zero_add, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single idx']
        · simp
        · intro idx _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ idx') h
      | wire w =>
        simp only [ArithCircuit.evalOp, zero_add, zero_mul, Finset.sum_const_zero]
        have hw_eq : (specCircuit hN hm C).evalPrefix (packAB A B) k.1 (Nat.le_of_lt k.2) w =
            (specCircuit hN hm C).evalPrefix (packAB A B) C.size le_rfl ⟨w.1, lt_trans w.2 k.2⟩ :=
          evalPrefix_mono (specCircuit hN hm C) (packAB A B) (Nat.le_of_lt k.2) le_rfl w
        rw [hw_eq]
        rw [Finset.sum_eq_single (⟨w.1, lt_trans w.2 k.2⟩ : Fin C.size)]
        · simp
        · intro j' _ hne
          have : w.1 ≠ j'.1 := fun h => hne (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k idx => aTerm k idx * packAB A B idx)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k j' => wTerm k j' * (specCircuit hN hm C).evalPrefix (packAB A B) C.size le_rfl j')]
  change _ = c₀.re + ∑ k, cTerm k +
      (∑ idx, ∑ k, aTerm k idx * packAB A B idx) +
      (∑ j', ∑ k, wTerm k j' * (specCircuit hN hm C).evalPrefix (packAB A B) C.size le_rfl j')
  ring

end Assembly

/-! ## Main Theorem (Verbatim Target Statement) -/

/-- **Main Theorem.**
For every fixed `a ∈ (0, 1)` and every `ε > 0`, let `m = ⌈N^a⌉` (`mOf a N`) and let
`omegaR a` (`ω_ℝ(1, a, 1)`) be the infimum of `β` for which arbitrary real `N × m` by `m × N`
matrix products have size `O(N^β)` arithmetic circuits over `{+, -, ×}` with real constants.
There is an integer `N₀(a, ε)` such that for all integers `N ≥ N₀`, every nonuniform real
straight-line circuit over `{+, -, ×, /, exp, ln}` with arbitrary real constants, defined on
all real inputs `(X, Q, K, V) ∈ ℝ^(N×m) × (ℝ^(m×m))^3` and computing exactly
`X + softmax_row((XQ)(XK)ᵀ)(XV)`, uses at least `N^(omegaR a - ε)` gates, counting every
operation once. -/
theorem main_theorem :
    ∀ (a : ℝ), 0 < a → a < 1 → ∀ (ε : ℝ), 0 < ε →
      ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
        ∀ (C : ExpLogCircuit (N * mOf a N)
            (N * mOf a N + (mOf a N * mOf a N + (mOf a N * mOf a N + mOf a N * mOf a N)))),
          C.DefinedEverywhere →
          AttentionComputes N (mOf a N) C →
          (N : ℝ) ^ (omegaR a - ε) ≤ (C.size : ℝ) := by
  intro a ha0 ha1 ε hε
  refine ⟨max 4 (max (Nat.ceil ((5 : ℝ) ^ (1 / a))) (Nat.ceil ((54 : ℝ) ^ (1 / ε)) + 1)), ?_⟩
  intro N hN0 C hdef hcomp
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN0
  have hN5a : Nat.ceil ((5 : ℝ) ^ (1 / a)) ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN0
  have hN54ε : Nat.ceil ((54 : ℝ) ^ (1 / ε)) + 1 ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN0
  have hm5 : 5 ≤ mOf a N := by
    unfold mOf
    have h1 : (5 : ℝ) ^ (1 / a) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN5a)
    have h2 : ((5 : ℝ) ^ (1 / a)) ^ a ≤ (N : ℝ) ^ a :=
      Real.rpow_le_rpow (by positivity) h1 ha0.le
    have h3 : ((5 : ℝ) ^ (1 / a)) ^ a = 5 := by
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel ha0.ne', Real.rpow_one]
    rw [h3] at h2
    have h4 : ⌈(5 : ℝ)⌉₊ ≤ ⌈(N : ℝ) ^ a⌉₊ := Nat.ceil_mono h2
    simpa using h4
  -- Step 1-4: Bilinear rank of (N/2, (m-1)/2) is at most 2 * C.size
  have hbr_half : HasBilinearRank (N / 2) ((mOf a N - 1) / 2) (2 * C.size) :=
    hasBilinearRank_of_attentionComputes hN4 hm5 C hdef hcomp
  -- Step 5a: 3 × 3 × 3 block splitting gives HasBilinearRank N (mOf a N) (54 * C.size)
  have hbr_full : HasBilinearRank N (mOf a N) (27 * (2 * C.size)) :=
    hasBilinearRank_block_split hbr_half (by omega) (by omega) (by omega) (by omega)
  -- Step 5b: Recursive tensor powering gives N ^ (omegaR a) ≤ 54 * C.size
  have hlb : (N : ℝ) ^ omegaR a ≤ ((27 * (2 * C.size) : ℕ) : ℝ) :=
    rpow_omegaR_le_of_hasBilinearRank ha0 ha1 (by omega) hbr_full
  -- Step 5c: Since N ≥ 54^(1/ε), 54 ≤ N^ε, so N^(omegaR a - ε) ≤ C.size
  have h54 : (54 : ℝ) ≤ (N : ℝ) ^ ε := by
    have h1 : (54 : ℝ) ^ (1 / ε) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil ((54 : ℝ) ^ (1 / ε)) ≤ N by omega))
    have h2 : ((54 : ℝ) ^ (1 / ε)) ^ ε ≤ (N : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) h1 hε.le
    have h3 : ((54 : ℝ) ^ (1 / ε)) ^ ε = 54 := by
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
    rwa [h3] at h2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNε_pos : (0 : ℝ) < (N : ℝ) ^ ε := Real.rpow_pos_of_pos hN_pos ε
  have hlb' : (N : ℝ) ^ omegaR a ≤ 54 * (C.size : ℝ) := by
    calc (N : ℝ) ^ omegaR a ≤ ((27 * (2 * C.size) : ℕ) : ℝ) := hlb
      _ = 54 * (C.size : ℝ) := by push_cast; ring
  have hsplit : (N : ℝ) ^ (omegaR a - ε) = (N : ℝ) ^ omegaR a / (N : ℝ) ^ ε :=
    Real.rpow_sub hN_pos (omegaR a) ε
  rw [hsplit, div_le_iff₀ hNε_pos]
  calc (N : ℝ) ^ omegaR a ≤ 54 * (C.size : ℝ) := hlb'
    _ ≤ (N : ℝ) ^ ε * (C.size : ℝ) := by gcongr
    _ = (C.size : ℝ) * (N : ℝ) ^ ε := mul_comm _ _

end SingleHeadAttentionLB
