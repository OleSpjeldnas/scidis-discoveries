import PosetConvergence.Defs

open scoped BigOperators ENNReal

namespace PosetConvergence

/-! ## Elementary Finite-Sum Doob Martingale Concentration Bound (Equation (6))

For any fixed `m` and `j ≤ m`, and any `R > 0`, we prove that for every `MarkedSystem`:
```
  E_ω [ E_{X_j} [ |ω.h X_j - u_j(ω)| ] ]
    ≤ 2 * R * √m + 4 * m * E_A [ max(A - R / 2, 0) ],
```
where `X_j` is uniform over rank-`j` subsets of `Fin m` and `u_j(ω) = E_{X_j}[ω.h X_j]`.
The entire martingale argument is pure finite sums over `Equiv.Perm (Fin m)`. -/

/-- The subset of `Fin m` consisting of the first `k` images of a permutation `σ`. -/
def prefixSet {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : ℕ) : Finset (Fin m) :=
  (Finset.univ.filter (fun i : Fin m => i.val < k)).image σ

lemma card_prefixSet {m : ℕ} (σ : Equiv.Perm (Fin m)) {k : ℕ} (hk : k ≤ m) :
    (prefixSet σ k).card = k := by
  rw [prefixSet, Finset.card_image_of_injective _ σ.injective]
  have hbij : (Finset.univ.filter (fun i : Fin m => i.val < k)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ h; exact Fin.ext h
    · intro n hn
      have hn' : n < k := Finset.mem_range.mp hn
      exact ⟨⟨n, lt_of_lt_of_le hn' hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
  simpa using hbij

/-- For `σ : Perm (Fin m)`, the set of permutations agreeing with `σ` on `{i | i.val < k}`. -/
def prefixClass {m : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin m)) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter (fun τ : Equiv.Perm (Fin m) => ∀ i : Fin m, i.val < k → τ i = σ i)

lemma mem_prefixClass_self {m : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin m)) : σ ∈ prefixClass k σ :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩

lemma prefixClass_eq_of_mem {m : ℕ} {k : ℕ} {σ τ : Equiv.Perm (Fin m)}
    (h : τ ∈ prefixClass k σ) : prefixClass k τ = prefixClass k σ := by
  have hag := (Finset.mem_filter.mp h).2
  ext ρ
  simp only [prefixClass, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hρ i hi; exact (hρ i hi).trans (hag i hi)
  · intro hρ i hi; exact (hρ i hi).trans (hag i hi).symm

lemma card_prefixClass_eq {m : ℕ} (k : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin m)) :
    (prefixClass k σ₁).card = (prefixClass k σ₂).card := by
  let ρ : Equiv.Perm (Fin m) := σ₂ * σ₁⁻¹
  refine Finset.card_bij (fun τ _ => ρ * τ) ?_ ?_ ?_
  · intro τ hτ
    have hag := (Finset.mem_filter.mp hτ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    simp [ρ, Equiv.Perm.mul_apply, hag i hi]
  · intro τ₁ _ τ₂ _ h
    exact mul_left_cancel h
  · intro τ hτ
    have hag := (Finset.mem_filter.mp hτ).2
    refine ⟨ρ⁻¹ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, by simp⟩
    simp [ρ, Equiv.Perm.mul_apply, hag i hi]

lemma card_prefixClass_pos {m : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin m)) :
    0 < (prefixClass k σ).card :=
  Finset.card_pos.mpr ⟨σ, mem_prefixClass_self k σ⟩

lemma prefixClass_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    prefixClass 0 σ = Finset.univ := by
  ext τ; simp [prefixClass]

lemma prefixClass_self {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    prefixClass m σ = {σ} := by
  ext τ
  simp only [prefixClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h; ext i; exact congrArg Fin.val (h i i.isLt)
  · rintro rfl; intro _ _; rfl

/-- Elementary finite conditional expectation given the first `k` coordinates of `σ`. -/
noncomputable def condExpPerm {m : ℕ} (k : ℕ) (f : Equiv.Perm (Fin m) → ℝ)
    (σ : Equiv.Perm (Fin m)) : ℝ :=
  (∑ τ ∈ prefixClass k σ, f τ) / ((prefixClass k σ).card : ℝ)

lemma condExpPerm_const {m : ℕ} (k : ℕ) (c : ℝ) (σ : Equiv.Perm (Fin m)) :
    condExpPerm k (fun _ => c) σ = c := by
  simp only [condExpPerm, Finset.sum_const, nsmul_eq_mul]
  have hpos : ((prefixClass k σ).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_prefixClass_pos k σ).ne'
  field_simp [hpos]

lemma condExpPerm_add {m : ℕ} (k : ℕ) (f g : Equiv.Perm (Fin m) → ℝ) (σ : Equiv.Perm (Fin m)) :
    condExpPerm k (fun τ => f τ + g τ) σ = condExpPerm k f σ + condExpPerm k g σ := by
  simp only [condExpPerm, Finset.sum_add_distrib, add_div]

lemma condExpPerm_sub {m : ℕ} (k : ℕ) (f g : Equiv.Perm (Fin m) → ℝ) (σ : Equiv.Perm (Fin m)) :
    condExpPerm k (fun τ => f τ - g τ) σ = condExpPerm k f σ - condExpPerm k g σ := by
  simp only [condExpPerm, Finset.sum_sub_distrib, sub_div]

lemma condExpPerm_eq_of_mem {m : ℕ} {k : ℕ} {f : Equiv.Perm (Fin m) → ℝ}
    {σ τ : Equiv.Perm (Fin m)} (h : τ ∈ prefixClass k σ) :
    condExpPerm k f τ = condExpPerm k f σ := by
  simp only [condExpPerm, prefixClass_eq_of_mem h]

lemma condExpPerm_zero {m : ℕ} (f : Equiv.Perm (Fin m) → ℝ) (σ : Equiv.Perm (Fin m)) :
    condExpPerm 0 f σ = (∑ τ : Equiv.Perm (Fin m), f τ) / (m.factorial : ℝ) := by
  simp [condExpPerm, prefixClass_zero, Fintype.card_perm, Fintype.card_fin]

lemma condExpPerm_self {m : ℕ} (f : Equiv.Perm (Fin m) → ℝ) (σ : Equiv.Perm (Fin m)) :
    condExpPerm m f σ = f σ := by
  simp [condExpPerm, prefixClass_self]

/-- Key projection identity: for any `k`-measurable `g`, `∑ g(σ) * condExp_k(f)(σ) = ∑ g(σ) * f(σ)`. -/
lemma sum_mul_condExpPerm {m : ℕ} (k : ℕ) (g f : Equiv.Perm (Fin m) → ℝ)
    (hg : ∀ σ τ, τ ∈ prefixClass k σ → g τ = g σ) :
    ∑ σ : Equiv.Perm (Fin m), g σ * condExpPerm k f σ =
    ∑ σ : Equiv.Perm (Fin m), g σ * f σ := by
  have hc_pos : ∀ σ : Equiv.Perm (Fin m), ((prefixClass k σ).card : ℝ) ≠ 0 :=
    fun σ => Nat.cast_ne_zero.mpr (card_prefixClass_pos k σ).ne'
  have hsym : ∀ σ τ : Equiv.Perm (Fin m), τ ∈ prefixClass k σ ↔ σ ∈ prefixClass k τ := by
    intro σ τ
    simp only [prefixClass, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  calc ∑ σ : Equiv.Perm (Fin m), g σ * condExpPerm k f σ
      = ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
          if τ ∈ prefixClass k σ then g σ * f τ / ((prefixClass k σ).card : ℝ) else 0 := by
        congr 1; funext σ
        rw [condExpPerm, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div, ← Finset.sum_filter]
        congr 1
        ext τ; simp
    _ = ∑ τ : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          if τ ∈ prefixClass k σ then g σ * f τ / ((prefixClass k σ).card : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ τ : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          if σ ∈ prefixClass k τ then g τ * f τ / ((prefixClass k τ).card : ℝ) else 0 := by
        congr 1; funext τ; congr 1; funext σ
        by_cases h : τ ∈ prefixClass k σ
        · have h' : σ ∈ prefixClass k τ := (hsym σ τ).mp h
          have hg' : g τ = g σ := hg σ τ h
          have hc' : (prefixClass k τ).card = (prefixClass k σ).card :=
            congrArg Finset.card (prefixClass_eq_of_mem h)
          simp [h, h', hg', hc']
        · have h' : σ ∉ prefixClass k τ := fun hm => h ((hsym σ τ).mpr hm)
          simp [h, h']
    _ = ∑ τ : Equiv.Perm (Fin m), g τ * f τ := by
        congr 1; funext τ
        rw [← Finset.sum_filter, show Finset.univ.filter (fun σ => σ ∈ prefixClass k τ) = prefixClass k τ by ext σ; simp,
          Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (hc_pos τ)]

lemma sum_condExpPerm {m : ℕ} (k : ℕ) (f : Equiv.Perm (Fin m) → ℝ) :
    ∑ σ : Equiv.Perm (Fin m), condExpPerm k f σ = ∑ σ : Equiv.Perm (Fin m), f σ := by
  simpa using sum_mul_condExpPerm k (fun _ => 1) f (fun _ _ _ => rfl)

lemma condExpPerm_idem {m : ℕ} (k : ℕ) (f : Equiv.Perm (Fin m) → ℝ) (σ : Equiv.Perm (Fin m)) :
    condExpPerm k (condExpPerm k f) σ = condExpPerm k f σ := by
  have h1 : ∀ τ ∈ prefixClass k σ, condExpPerm k f τ = condExpPerm k f σ :=
    fun τ hτ => condExpPerm_eq_of_mem hτ
  unfold condExpPerm
  rw [show ∑ τ ∈ prefixClass k σ, (∑ ρ ∈ prefixClass k τ, f ρ) / ↑(prefixClass k τ).card =
      ∑ τ ∈ prefixClass k σ, condExpPerm k f τ from rfl,
    Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have hc : ((prefixClass k σ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_prefixClass_pos k σ).ne'
  rw [mul_div_cancel_left₀ _ hc]
  rfl

lemma condExpPerm_of_measurable {m : ℕ} (k : ℕ) (g : Equiv.Perm (Fin m) → ℝ)
    (hg : ∀ σ τ, τ ∈ prefixClass k σ → g τ = g σ) (σ : Equiv.Perm (Fin m)) :
    condExpPerm k g σ = g σ := by
  rw [condExpPerm, Finset.sum_congr rfl (fun τ hτ => hg σ τ hτ), Finset.sum_const, nsmul_eq_mul]
  have hc : ((prefixClass k σ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_prefixClass_pos k σ).ne'
  rw [mul_div_cancel_left₀ _ hc]

lemma condExpPerm_tower {m : ℕ} {k l : ℕ} (hkl : k ≤ l) (f : Equiv.Perm (Fin m) → ℝ)
    (σ : Equiv.Perm (Fin m)) :
    condExpPerm k (condExpPerm l f) σ = condExpPerm k f σ := by
  have hc_pos : ∀ ρ : Equiv.Perm (Fin m), ((prefixClass l ρ).card : ℝ) ≠ 0 :=
    fun ρ => Nat.cast_ne_zero.mpr (card_prefixClass_pos l ρ).ne'
  have hck_pos : ((prefixClass k σ).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_prefixClass_pos k σ).ne'
  have hsub : ∀ τ ∈ prefixClass k σ, ∀ ρ ∈ prefixClass l τ, ρ ∈ prefixClass k σ := by
    intro τ hτ ρ hρ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    exact ((Finset.mem_filter.mp hρ).2 i (lt_of_lt_of_le hi hkl)).trans ((Finset.mem_filter.mp hτ).2 i hi)
  have hsym : ∀ τ ρ : Equiv.Perm (Fin m), ρ ∈ prefixClass l τ ↔ τ ∈ prefixClass l ρ := by
    intro τ ρ; simp only [prefixClass, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  have hsum_eq : ∑ τ ∈ prefixClass k σ, condExpPerm l f τ = ∑ τ ∈ prefixClass k σ, f τ := by
        calc ∑ τ ∈ prefixClass k σ, condExpPerm l f τ
            = ∑ τ ∈ prefixClass k σ, ∑ ρ ∈ prefixClass k σ,
                if ρ ∈ prefixClass l τ then f ρ / ((prefixClass l τ).card : ℝ) else 0 := by
              refine Finset.sum_congr rfl (fun τ hτ => ?_)
              rw [condExpPerm, Finset.sum_div, ← Finset.sum_filter]
              congr 1; ext ρ
              simp only [Finset.mem_filter]
              constructor
              · intro hρ; exact ⟨hsub τ hτ ρ hρ, hρ⟩
              · exact And.right
          _ = ∑ ρ ∈ prefixClass k σ, ∑ τ ∈ prefixClass k σ,
                if ρ ∈ prefixClass l τ then f ρ / ((prefixClass l τ).card : ℝ) else 0 :=
              Finset.sum_comm
          _ = ∑ ρ ∈ prefixClass k σ, ∑ τ ∈ prefixClass k σ,
                if τ ∈ prefixClass l ρ then f ρ / ((prefixClass l ρ).card : ℝ) else 0 := by
              refine Finset.sum_congr rfl (fun ρ _ => Finset.sum_congr rfl (fun τ _ => ?_))
              by_cases h : ρ ∈ prefixClass l τ
              · have h' : τ ∈ prefixClass l ρ := (hsym τ ρ).mp h
                have hc' : (prefixClass l τ).card = (prefixClass l ρ).card :=
                  congrArg Finset.card (prefixClass_eq_of_mem h')
                simp [h, h', hc']
              · have h' : τ ∉ prefixClass l ρ := fun hm => h ((hsym τ ρ).mpr hm)
                simp [h, h']
          _ = ∑ ρ ∈ prefixClass k σ, f ρ := by
              refine Finset.sum_congr rfl (fun ρ hρ => ?_)
              have hfilt : (prefixClass k σ).filter (fun τ => τ ∈ prefixClass l ρ) = prefixClass l ρ := by
                ext τ; simp only [Finset.mem_filter]
                constructor
                · exact And.right
                · intro hτ; exact ⟨hsub ρ hρ τ hτ, hτ⟩
              rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul,
                mul_div_cancel₀ _ (hc_pos ρ)]
  show (∑ τ ∈ prefixClass k σ, condExpPerm l f τ) / ((prefixClass k σ).card : ℝ) =
      (∑ τ ∈ prefixClass k σ, f τ) / ((prefixClass k σ).card : ℝ)
  rw [hsum_eq]

/-- Clamping function `clamp(-R, R, x)`. -/
def clampR (R x : ℝ) : ℝ := max (-R) (min R x)

lemma abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampR R x| ≤ R := by
  rw [abs_le]
  dsimp [clampR]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

/-- Positive excess function `φ_R(x) = max(|x| - R, 0)`. -/
def excessR (R x : ℝ) : ℝ := max (|x| - R) 0

lemma excessR_nonneg (R x : ℝ) : 0 ≤ excessR R x := le_max_right _ _

lemma abs_sub_clampR_eq_excessR {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |x - clampR R x| = excessR R x := by
  dsimp [clampR, excessR]
  by_cases h1 : R ≤ x
  · have hmin : min R x = R := min_eq_left h1
    have hmax : max (-R) R = R := max_eq_right (by linarith)
    have h1' : x - R ≥ 0 := by linarith
    have h2' : x ≥ 0 := by linarith
    rw [hmin, hmax, abs_of_nonneg h1', abs_of_nonneg h2', max_eq_left (by linarith)]
  · by_cases h2 : x ≤ -R
    · have hmin : min R x = x := min_eq_right (by linarith)
      have hmax : max (-R) x = -R := max_eq_left h2
      have h1' : x - (-R) ≤ 0 := by linarith
      have h2' : x ≤ 0 := by linarith
      rw [hmin, hmax, abs_of_nonpos h1', abs_of_nonpos h2', max_eq_left (by linarith)]
      ring
    · push_neg at h1 h2
      have hmin : min R x = x := min_eq_right h1.le
      have hmax : max (-R) x = x := max_eq_right h2.le
      rw [hmin, hmax, sub_self, abs_zero, max_eq_right]
      have : |x| ≤ R := abs_le.mpr ⟨h2.le, h1.le⟩
      linarith

lemma excessR_avg_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (R : ℝ) :
    excessR R ((∑ i ∈ s, f i) / (s.card : ℝ)) ≤ (∑ i ∈ s, excessR R (f i)) / (s.card : ℝ) := by
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  apply max_le
  · rw [le_div_iff₀ hpos]
    have htri : |(∑ i ∈ s, f i) / (s.card : ℝ)| ≤ (∑ i ∈ s, |f i|) / (s.card : ℝ) := by
      rw [abs_div, abs_of_pos hpos]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hpos.le
    calc (|(∑ i ∈ s, f i) / (s.card : ℝ)| - R) * (s.card : ℝ)
        ≤ ((∑ i ∈ s, |f i|) / (s.card : ℝ) - R) * (s.card : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos.le
      _ = ∑ i ∈ s, (|f i| - R) := by
          rw [sub_mul, div_mul_cancel₀ _ hpos.ne', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ i ∈ s, excessR R (f i) :=
          Finset.sum_le_sum (fun i _ => le_max_left _ _)
  · exact div_nonneg (Finset.sum_nonneg (fun _ _ => excessR_nonneg _ _)) hpos.le

lemma excessR_add_le (R a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    excessR R (a + b) ≤ excessR (R / 2) a + excessR (R / 2) b := by
  dsimp [excessR]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg ha, abs_of_nonneg hb]
  apply max_le
  · have h1 := le_max_left (a - R / 2) 0
    have h2 := le_max_left (b - R / 2) 0
    linarith
  · linarith [le_max_right (a - R / 2) 0, le_max_right (b - R / 2) 0]

lemma excessR_abs_le_of_le {R x y : ℝ} (h : |x| ≤ y) :
    excessR R x ≤ excessR R y := by
  dsimp [excessR]
  have hy : 0 ≤ y := (abs_nonneg x).trans h
  rw [abs_of_nonneg hy]
  exact max_le_max (by linarith) le_rfl

/-- Cauchy-Schwarz for finite sums: `(∑ |a| / N) ≤ √(∑ a² / N)`. -/
lemma avg_abs_le_sqrt_avg_sq {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    (∑ i ∈ s, |f i|) / (s.card : ℝ) ≤ Real.sqrt ((∑ i ∈ s, (f i) ^ 2) / (s.card : ℝ)) := by
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hsq : ((∑ i ∈ s, |f i|) / (s.card : ℝ)) ^ 2 ≤ (∑ i ∈ s, (f i) ^ 2) / (s.card : ℝ) := by
    have hcs : (∑ i ∈ s, |f i|) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
      have hvar : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (|f i| - |f j|) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have hexp : ∑ i ∈ s, ∑ j ∈ s, (|f i| - |f j|) ^ 2 =
          2 * (s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, |f i|) ^ 2 := by
        simp_rw [sub_sq, sq_abs, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]
        have hmid : ∑ i ∈ s, ∑ j ∈ s, 2 * |f i| * |f j| = 2 * (∑ i ∈ s, |f i|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hmid]
        have hsq_left : ∑ i ∈ s, (s.card : ℝ) * (f i) ^ 2 = (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
          rw [← Finset.mul_sum]
        rw [hsq_left]
        ring
      linarith
    rw [div_pow, div_le_div_iff₀ (pow_pos hpos 2) hpos]
    nlinarith
  calc (∑ i ∈ s, |f i|) / (s.card : ℝ)
      = Real.sqrt (((∑ i ∈ s, |f i|) / (s.card : ℝ)) ^ 2) :=
        (Real.sqrt_sq (div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hpos.le)).symm
    _ ≤ Real.sqrt ((∑ i ∈ s, (f i) ^ 2) / (s.card : ℝ)) := Real.sqrt_le_sqrt hsq

/-- Transposition identity for `Z_k` parameterized by the new coordinate `c ∉ prefixSet σ k`:
`condExp (k+1) f σ - condExp k f σ` is the average over `c ∈ (prefixSet σ k)ᶜ` of
`condExp (k+1) (fun τ => f τ - f (Equiv.swap (σ ⟨k, hk⟩) c * τ)) σ`. -/
lemma martingale_diff_eq_swap_avg_coord {m : ℕ} (k : ℕ) (hk : k < m)
    (f : Equiv.Perm (Fin m) → ℝ) (σ : Equiv.Perm (Fin m)) :
    let avail := (prefixSet σ k)ᶜ
    condExpPerm (k + 1) f σ - condExpPerm k f σ =
      (∑ c ∈ avail, condExpPerm (k + 1)
        (fun τ => f τ - f (Equiv.swap (σ ⟨k, hk⟩) c * τ)) σ) /
      (avail.card : ℝ) := by
  intro avail
  have havail_card : avail.card = m - k := by
    rw [Finset.card_compl, card_prefixSet σ hk.le]; simp
  have havail_pos : (0 : ℝ) < avail.card := Nat.cast_pos.mpr (by rw [havail_card]; omega)
  have hswap_fix : ∀ c ∈ avail, ∀ i : Fin m, i.val < k →
      Equiv.swap (σ ⟨k, hk⟩) c (σ i) = σ i := by
    intro c hc i hi
    have hne1 : σ i ≠ σ ⟨k, hk⟩ := fun h => by
      have := congrArg Fin.val (σ.injective h); dsimp at this; omega
    have hne2 : σ i ≠ c := fun h => by
      have hm : c ∈ prefixSet σ k := by
        rw [← h]; exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      exact (Finset.mem_compl.mp hc) hm
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hmem_image : ∀ c ∈ avail, ∀ ρ ∈ prefixClass (k + 1) σ,
      Equiv.swap (σ ⟨k, hk⟩) c * ρ ∈ prefixClass k σ := by
    intro c hc ρ hρ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    have hρi : ρ i = σ i := (Finset.mem_filter.mp hρ).2 i (by omega)
    simp [Equiv.Perm.mul_apply, hρi, hswap_fix c hc i hi]
  have hdisj : Set.PairwiseDisjoint (avail : Set (Fin m))
      (fun c => (prefixClass (k + 1) σ).image (fun ρ => Equiv.swap (σ ⟨k, hk⟩) c * ρ)) := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro τ h₁ h₂
    obtain ⟨ρ₁, hρ₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨ρ₂, hρ₂, heq⟩ := Finset.mem_image.mp h₂
    have hval := congrArg (fun p : Equiv.Perm (Fin m) => p ⟨k, hk⟩) heq
    have hρ₁k : ρ₁ ⟨k, hk⟩ = σ ⟨k, hk⟩ := (Finset.mem_filter.mp hρ₁).2 ⟨k, hk⟩ (Nat.lt_succ_self k)
    have hρ₂k : ρ₂ ⟨k, hk⟩ = σ ⟨k, hk⟩ := (Finset.mem_filter.mp hρ₂).2 ⟨k, hk⟩ (Nat.lt_succ_self k)
    simp only [Equiv.Perm.mul_apply, hρ₁k, hρ₂k, Equiv.swap_apply_left] at hval
    exact hne hval.symm
  have hcov : avail.biUnion (fun c =>
      (prefixClass (k + 1) σ).image (fun ρ => Equiv.swap (σ ⟨k, hk⟩) c * ρ)) =
      prefixClass k σ := by
    ext τ
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨c, hc, ρ, hρ, rfl⟩
      exact hmem_image c hc ρ hρ
    · intro hτ
      let c : Fin m := τ ⟨k, hk⟩
      have hc_mem : c ∈ avail := by
        rw [Finset.mem_compl]
        intro hcm
        obtain ⟨i, hi, hieq⟩ := Finset.mem_image.mp hcm
        have hilt := (Finset.mem_filter.mp hi).2
        have hτi := (Finset.mem_filter.mp hτ).2 i hilt
        have : τ i = τ ⟨k, hk⟩ := hτi.trans hieq
        have := congrArg Fin.val (τ.injective this)
        dsimp at this; omega
      let ρ := Equiv.swap (σ ⟨k, hk⟩) c * τ
      have hρmem : ρ ∈ prefixClass (k + 1) σ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
        by_cases hik : i = ⟨k, hk⟩
        · subst hik; simp [ρ, c, Equiv.Perm.mul_apply]
        · have hilt : i.val < k := by
            have : i.val ≠ k := fun h => hik (Fin.ext h)
            omega
          have hτi := (Finset.mem_filter.mp hτ).2 i hilt
          simp [ρ, Equiv.Perm.mul_apply, hτi, hswap_fix c hc_mem i hilt]
      refine ⟨c, hc_mem, ρ, hρmem, ?_⟩
      simp [ρ, ← mul_assoc]
  have hpart : ∑ τ ∈ prefixClass k σ, f τ =
      ∑ c ∈ avail, ∑ ρ ∈ prefixClass (k + 1) σ, f (Equiv.swap (σ ⟨k, hk⟩) c * ρ) := by
    rw [← hcov, Finset.sum_biUnion hdisj]
    congr 1; funext c
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel h)]
  have hcard_rel : (prefixClass k σ).card = avail.card * (prefixClass (k + 1) σ).card := by
    rw [← hcov, Finset.card_biUnion hdisj]
    have hconst : ∀ c ∈ avail,
        ((prefixClass (k + 1) σ).image (fun ρ => Equiv.swap (σ ⟨k, hk⟩) c * ρ)).card =
        (prefixClass (k + 1) σ).card :=
      fun c _ => Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun c _ => condExpPerm_sub _ _ _ _)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ havail_pos.ne']
  congr 1
  simp only [condExpPerm, ← Finset.sum_div, ← hpart]
  rw [hcard_rel, Nat.cast_mul, div_div, mul_comm (avail.card : ℝ)]

/-- Fixed-realization Doob martingale bound for a single `h : Finset (Fin m) → ℤ` (antitone).
This is purely finite algebra over `Equiv.Perm (Fin m)` and `Finset`. -/
theorem martingale_concentration_fixed {m j : ℕ} (hj : j ≤ m)
    (h : Finset (Fin m) → ℤ)
    (hanti : ∀ x y : Finset (Fin m), x ⊆ y → h y ≤ h x)
    (R : ℝ) (hR : 0 < R) :
    let f (σ : Equiv.Perm (Fin m)) : ℝ := (h (prefixSet σ j) : ℝ)
    let u : ℝ := (∑ σ : Equiv.Perm (Fin m), f σ) / (m.factorial : ℝ)
    let edgeExcess : ℝ :=
      if hpos : 0 < j then
        (∑ σ : Equiv.Perm (Fin m),
          excessR (R / 2) ((h (prefixSet σ (j - 1)) - h (prefixSet σ j) : ℤ) : ℝ)) /
        (m.factorial : ℝ)
      else 0
    (∑ σ : Equiv.Perm (Fin m), |f σ - u|) / (m.factorial : ℝ)
      ≤ 2 * R * Real.sqrt m + 4 * (m : ℝ) * edgeExcess := by
  intro f u edgeExcess
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  by_cases hj0 : j = 0
  · subst hj0
    have hf_const : ∀ σ : Equiv.Perm (Fin m), f σ = (h ∅ : ℝ) := by
      intro σ; simp [f, prefixSet]
    have hu_eq : u = (h ∅ : ℝ) := by
      simp [u, hf_const, Fintype.card_perm, Fintype.card_fin, hfac_pos.ne']
    have hzero : (∑ σ : Equiv.Perm (Fin m), |f σ - u|) / (m.factorial : ℝ) = 0 := by
      simp [hf_const, hu_eq]
    rw [hzero]
    simp [edgeExcess]; positivity
  · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
    -- Define Doob martingale differences Z_k = Y_{k+1} - Y_k.
    let Y (k : ℕ) (σ : Equiv.Perm (Fin m)) : ℝ := condExpPerm k f σ
    let Z (k : ℕ) (σ : Equiv.Perm (Fin m)) : ℝ := Y (k + 1) σ - Y k σ
    -- Telescope: f σ - u = ∑_{k < j} Z k σ.
    have hY_j : ∀ σ, Y j σ = f σ := by
      intro σ
      apply condExpPerm_of_measurable
      intro ρ τ hτ
      have hag := (Finset.mem_filter.mp hτ).2
      have hset : prefixSet τ j = prefixSet ρ j := by
        simp only [prefixSet]
        refine Finset.image_congr (fun i hi => hag i (Finset.mem_filter.mp hi).2)
      simp [f, hset]
    have htele : ∀ σ, f σ - u = ∑ k ∈ Finset.range j, Z k σ := by
      intro σ
      rw [← hY_j σ, show u = Y 0 σ from (condExpPerm_zero f σ).symm]
      have hgen : ∀ n : ℕ, Y n σ - Y 0 σ = ∑ k ∈ Finset.range n, Z k σ := by
        intro n
        induction n with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ← ih]; dsimp [Z]; ring
      exact hgen j
    -- Split Z_k = Z'_k + Z''_k via clamping at ±R and recentering.
    let C (k : ℕ) (σ : Equiv.Perm (Fin m)) : ℝ := clampR R (Z k σ)
    let Z1 (k : ℕ) (σ : Equiv.Perm (Fin m)) : ℝ := C k σ - condExpPerm k (C k) σ
    let Z2 (k : ℕ) (σ : Equiv.Perm (Fin m)) : ℝ := (Z k σ - C k σ) - condExpPerm k (fun τ => Z k τ - C k τ) σ
    have hZ_split : ∀ k σ, Z k σ = Z1 k σ + Z2 k σ := by
      intro k σ
      have hcondZ : condExpPerm k (Z k) σ = 0 := by
        dsimp [Z, Y]
        rw [condExpPerm_sub, condExpPerm_tower (Nat.le_succ k), condExpPerm_idem, sub_self]
      dsimp [Z1, Z2]
      have hsub := condExpPerm_sub k (Z k) (C k) σ
      linarith
    have hZ1_bound : ∀ k σ, |Z1 k σ| ≤ 2 * R := by
      intro k σ
      have h1 : |C k σ| ≤ R := abs_clampR_le hR.le _
      have h2 : |condExpPerm k (C k) σ| ≤ R := by
        have hc_pos : (0 : ℝ) < (prefixClass k σ).card := Nat.cast_pos.mpr (card_prefixClass_pos k σ)
        rw [condExpPerm, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos]
        calc |∑ τ ∈ prefixClass k σ, C k τ|
            ≤ ∑ τ ∈ prefixClass k σ, |C k τ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _τ ∈ prefixClass k σ, R := Finset.sum_le_sum (fun _ _ => abs_clampR_le hR.le _)
          _ = R * (prefixClass k σ).card := by simp [mul_comm]
      have := abs_sub (C k σ) (condExpPerm k (C k) σ)
      linarith
    have hZ1_meas : ∀ k σ τ, τ ∈ prefixClass (k + 1) σ → Z1 k τ = Z1 k σ := by
      intro k σ τ hτ
      have hZ_m : Z k τ = Z k σ := by
        dsimp [Z, Y]
        rw [condExpPerm_eq_of_mem hτ]
        have hτk : τ ∈ prefixClass k σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i hi => (Finset.mem_filter.mp hτ).2 i (by omega)⟩
        rw [condExpPerm_eq_of_mem hτk]
      have hτk : τ ∈ prefixClass k σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i hi => (Finset.mem_filter.mp hτ).2 i (by omega)⟩
      dsimp [Z1, C]
      rw [hZ_m, condExpPerm_eq_of_mem hτk]
    have hZ1_orth : ∀ k l, k < l →
        ∑ σ : Equiv.Perm (Fin m), Z1 k σ * Z1 l σ = 0 := by
      intro k l hkl
      have hg : ∀ σ τ, τ ∈ prefixClass l σ → Z1 k τ = Z1 k σ := fun σ τ hτ =>
        hZ1_meas k σ τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i hi => (Finset.mem_filter.mp hτ).2 i (by omega)⟩)
      have hmul : ∑ σ : Equiv.Perm (Fin m), Z1 k σ * Z1 l σ =
          ∑ σ : Equiv.Perm (Fin m), Z1 k σ * C l σ -
          ∑ σ : Equiv.Perm (Fin m), Z1 k σ * condExpPerm l (C l) σ := by
        rw [← Finset.sum_sub_distrib]
        congr 1; funext σ; dsimp [Z1]; ring
      rw [hmul, sum_mul_condExpPerm l (Z1 k) (C l) hg, sub_self]
    -- Second moment bound for ∑_{k < j} Z1 k.
    have hS1_sq : ∑ σ : Equiv.Perm (Fin m), (∑ k ∈ Finset.range j, Z1 k σ) ^ 2 =
        ∑ k ∈ Finset.range j, ∑ σ : Equiv.Perm (Fin m), (Z1 k σ) ^ 2 := by
      calc ∑ σ : Equiv.Perm (Fin m), (∑ k ∈ Finset.range j, Z1 k σ) ^ 2
          = ∑ σ : Equiv.Perm (Fin m), ∑ k ∈ Finset.range j, ∑ l ∈ Finset.range j, Z1 k σ * Z1 l σ := by
            congr 1; funext σ; rw [sq, Finset.sum_mul_sum]
        _ = ∑ k ∈ Finset.range j, ∑ l ∈ Finset.range j, ∑ σ : Equiv.Perm (Fin m), Z1 k σ * Z1 l σ := by
            rw [Finset.sum_comm]
            congr 1; funext k; rw [Finset.sum_comm]
        _ = ∑ k ∈ Finset.range j, ∑ σ : Equiv.Perm (Fin m), (Z1 k σ) ^ 2 := by
            refine Finset.sum_congr rfl (fun k hk => ?_)
            rw [Finset.sum_eq_single k]
            · congr 1; funext σ; ring
            · intro l _ hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · calc ∑ σ, Z1 k σ * Z1 l σ = ∑ σ, Z1 l σ * Z1 k σ := by
                      congr 1; funext σ; ring
                  _ = 0 := hZ1_orth l k hlt
              · exact hZ1_orth k l hgt
            · intro hnot; exact (hnot hk).elim
    have hS1_bound : (∑ σ : Equiv.Perm (Fin m), |∑ k ∈ Finset.range j, Z1 k σ|) / (m.factorial : ℝ)
        ≤ 2 * R * Real.sqrt m := by
      have hcard : (Finset.univ : Finset (Equiv.Perm (Fin m))).card = m.factorial := by
        simp [Fintype.card_perm, Fintype.card_fin]
      calc (∑ σ : Equiv.Perm (Fin m), |∑ k ∈ Finset.range j, Z1 k σ|) / (m.factorial : ℝ)
          ≤ Real.sqrt ((∑ σ : Equiv.Perm (Fin m), (∑ k ∈ Finset.range j, Z1 k σ) ^ 2) / (m.factorial : ℝ)) := by
            simpa [hcard] using avg_abs_le_sqrt_avg_sq Finset.univ Finset.univ_nonempty
              (fun σ => ∑ k ∈ Finset.range j, Z1 k σ)
        _ = Real.sqrt ((∑ k ∈ Finset.range j, ∑ σ : Equiv.Perm (Fin m), (Z1 k σ) ^ 2) / (m.factorial : ℝ)) := by
            rw [hS1_sq]
        _ ≤ Real.sqrt ((∑ _k ∈ Finset.range j, (m.factorial : ℝ) * (4 * R ^ 2)) / (m.factorial : ℝ)) := by
            apply Real.sqrt_le_sqrt
            apply div_le_div_of_nonneg_right _ hfac_pos.le
            refine Finset.sum_le_sum (fun k _ => ?_)
            calc ∑ σ : Equiv.Perm (Fin m), (Z1 k σ) ^ 2
                ≤ ∑ _σ : Equiv.Perm (Fin m), (2 * R) ^ 2 := by
                  refine Finset.sum_le_sum (fun σ _ => ?_)
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hZ1_bound k σ) 2
              _ = (m.factorial : ℝ) * (4 * R ^ 2) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
        _ = Real.sqrt ((j : ℝ) * (4 * R ^ 2)) := by
            congr 1; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hfac_pos.ne']
        _ ≤ Real.sqrt ((m : ℝ) * (4 * R ^ 2)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity))
        _ = 2 * R * Real.sqrt m := by
            rw [Real.sqrt_mul (by positivity), show 4 * R ^ 2 = (2 * R) ^ 2 by ring,
              Real.sqrt_sq (by linarith), mul_comm]
    -- First moment bound for Z2_k.
    have hZ2_k : ∀ k ∈ Finset.range j,
        (∑ σ : Equiv.Perm (Fin m), |Z2 k σ|) / (m.factorial : ℝ) ≤
        2 * (∑ σ : Equiv.Perm (Fin m), excessR R (Z k σ)) / (m.factorial : ℝ) := by
      intro k _
      have htri : ∀ σ, |Z2 k σ| ≤ excessR R (Z k σ) + condExpPerm k (fun τ => excessR R (Z k τ)) σ := by
        intro σ
        dsimp [Z2]
        have h1 : |Z k σ - C k σ| = excessR R (Z k σ) := abs_sub_clampR_eq_excessR hR.le _
        have hc_pos : (0 : ℝ) < (prefixClass k σ).card := Nat.cast_pos.mpr (card_prefixClass_pos k σ)
        have h2 : |condExpPerm k (fun τ => Z k τ - C k τ) σ| ≤ condExpPerm k (fun τ => excessR R (Z k τ)) σ := by
          simp only [condExpPerm, abs_div, abs_of_pos hc_pos]
          apply div_le_div_of_nonneg_right _ hc_pos.le
          calc |∑ τ ∈ prefixClass k σ, (Z k τ - C k τ)|
              ≤ ∑ τ ∈ prefixClass k σ, |Z k τ - C k τ| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ τ ∈ prefixClass k σ, excessR R (Z k τ) := by
                congr 1; funext τ; exact abs_sub_clampR_eq_excessR hR.le _
        calc |(Z k σ - C k σ) - condExpPerm k (fun τ => Z k τ - C k τ) σ|
            ≤ |Z k σ - C k σ| + |condExpPerm k (fun τ => Z k τ - C k τ) σ| := abs_sub _ _
          _ ≤ excessR R (Z k σ) + condExpPerm k (fun τ => excessR R (Z k τ)) σ := by linarith
      apply div_le_div_of_nonneg_right _ hfac_pos.le
      calc ∑ σ, |Z2 k σ|
          ≤ ∑ σ, (excessR R (Z k σ) + condExpPerm k (fun τ => excessR R (Z k τ)) σ) :=
            Finset.sum_le_sum (fun σ _ => htri σ)
        _ = (∑ σ, excessR R (Z k σ)) + ∑ σ, condExpPerm k (fun τ => excessR R (Z k τ)) σ :=
            Finset.sum_add_distrib
        _ = 2 * ∑ σ, excessR R (Z k σ) := by rw [sum_condExpPerm]; ring
    -- Bound E[excessR R (Z_k)] ≤ 2 * edgeExcess via transposition coupling!
    have hZ_excess : ∀ k ∈ Finset.range j,
        (∑ σ : Equiv.Perm (Fin m), excessR R (Z k σ)) / (m.factorial : ℝ) ≤ 2 * edgeExcess := by
      intro k hk
      have hkj : k < j := Finset.mem_range.mp hk
      have hkm : k < m := lt_of_lt_of_le hkj hj
      have hmk_pos : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.mpr (by omega)
      -- Pointwise Jensen on Z k σ using swap-coupling with c ∉ prefixSet σ k.
      have hpw : ∀ σ : Equiv.Perm (Fin m),
          excessR R (Z k σ) ≤
          (∑ c ∈ (prefixSet σ k)ᶜ, condExpPerm (k + 1)
            (fun τ => excessR R (f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ))) σ) /
          ((m - k : ℕ) : ℝ) := by
        intro σ
        have havail_card : (prefixSet σ k)ᶜ.card = m - k := by
          rw [Finset.card_compl, card_prefixSet σ hkm.le]; simp
        have havail_ne : (prefixSet σ k)ᶜ.Nonempty := Finset.card_pos.mp (by rw [havail_card]; omega)
        have hswap_eq : Z k σ =
            (∑ c ∈ (prefixSet σ k)ᶜ, condExpPerm (k + 1)
              (fun τ => f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ)) σ) /
            ((m - k : ℕ) : ℝ) := by
          have h := martingale_diff_eq_swap_avg_coord k hkm f σ
          rw [show Z k σ = condExpPerm (k + 1) f σ - condExpPerm k f σ from rfl, h, havail_card]
          congr 1
          refine Finset.sum_congr rfl (fun c _ => ?_)
          dsimp [condExpPerm]; congr 1
          refine Finset.sum_congr rfl (fun τ hτ => ?_)
          have hτk : τ ⟨k, hkm⟩ = σ ⟨k, hkm⟩ := (Finset.mem_filter.mp hτ).2 ⟨k, hkm⟩ (Nat.lt_succ_self k)
          rw [hτk]
        rw [hswap_eq]
        calc excessR R ((∑ c ∈ (prefixSet σ k)ᶜ, condExpPerm (k + 1)
                (fun τ => f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ)) σ) / ((m - k : ℕ) : ℝ))
            ≤ (∑ c ∈ (prefixSet σ k)ᶜ, excessR R (condExpPerm (k + 1)
                (fun τ => f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ)) σ)) / ((m - k : ℕ) : ℝ) := by
              simpa [havail_card] using excessR_avg_le (prefixSet σ k)ᶜ havail_ne _ R
          _ ≤ (∑ c ∈ (prefixSet σ k)ᶜ, condExpPerm (k + 1)
                (fun τ => excessR R (f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ))) σ) / ((m - k : ℕ) : ℝ) := by
              apply div_le_div_of_nonneg_right _ hmk_pos.le
              refine Finset.sum_le_sum (fun c _ => ?_)
              exact excessR_avg_le (prefixClass (k + 1) σ) ⟨σ, mem_prefixClass_self _ _⟩ _ R
      -- For fixed c, indicator `c ∉ prefixSet σ k` is (k+1)-measurable!
      have hind_meas : ∀ c (σ τ : Equiv.Perm (Fin m)), τ ∈ prefixClass (k + 1) σ →
          (if c ∉ prefixSet τ k then (1 : ℝ) else 0) = (if c ∉ prefixSet σ k then 1 else 0) := by
        intro c σ τ hτ
        have hset : prefixSet τ k = prefixSet σ k := by
          simp only [prefixSet]
          refine Finset.image_congr (fun i hi =>
            (Finset.mem_filter.mp hτ).2 i (by have := (Finset.mem_filter.mp hi).2; omega))
        simp [hset]
      have hsum_pw : ∑ σ : Equiv.Perm (Fin m), excessR R (Z k σ) ≤
          (∑ τ : Equiv.Perm (Fin m), ∑ c ∈ (prefixSet τ k)ᶜ,
            excessR R (f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ))) / ((m - k : ℕ) : ℝ) := by
        calc ∑ σ, excessR R (Z k σ)
            ≤ ∑ σ, (∑ c ∈ (prefixSet σ k)ᶜ, condExpPerm (k + 1)
                (fun τ => excessR R (f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ))) σ) / ((m - k : ℕ) : ℝ) :=
              Finset.sum_le_sum (fun σ _ => hpw σ)
          _ = (∑ σ, ∑ c : Fin m,
                (if c ∉ prefixSet σ k then (1 : ℝ) else 0) *
                condExpPerm (k + 1) (fun τ => excessR R (f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ))) σ) /
              ((m - k : ℕ) : ℝ) := by
              rw [← Finset.sum_div]; congr 1; congr 1; funext σ
              have hsimp : ∀ c : Fin m,
                  (if c ∉ prefixSet σ k then (1 : ℝ) else 0) *
                    condExpPerm (k + 1) (fun τ => excessR R (f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ))) σ =
                  if c ∉ prefixSet σ k then
                    condExpPerm (k + 1) (fun τ => excessR R (f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ))) σ
                  else 0 := fun c => by split_ifs <;> ring
              simp_rw [hsimp, ← Finset.sum_filter]
              congr 1; ext c; simp
          _ = (∑ c : Fin m, ∑ σ : Equiv.Perm (Fin m),
                (if c ∉ prefixSet σ k then (1 : ℝ) else 0) *
                condExpPerm (k + 1) (fun τ => excessR R (f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ))) σ) /
              ((m - k : ℕ) : ℝ) := by
              congr 1; exact Finset.sum_comm
          _ = (∑ c : Fin m, ∑ τ : Equiv.Perm (Fin m),
                (if c ∉ prefixSet τ k then (1 : ℝ) else 0) *
                excessR R (f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ))) /
              ((m - k : ℕ) : ℝ) := by
              congr 1; congr 1; funext c
              exact sum_mul_condExpPerm (k + 1) _ _ (hind_meas c)
          _ = (∑ τ : Equiv.Perm (Fin m), ∑ c ∈ (prefixSet τ k)ᶜ,
                excessR R (f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ))) / ((m - k : ℕ) : ℝ) := by
              congr 1; rw [Finset.sum_comm]
              congr 1; funext τ
              have hsimp : ∀ c : Fin m,
                  (if c ∉ prefixSet τ k then (1 : ℝ) else 0) *
                    excessR R (f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ)) =
                  if c ∉ prefixSet τ k then
                    excessR R (f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ))
                  else 0 := fun c => by split_ifs <;> ring
              simp_rw [hsimp, ← Finset.sum_filter]
              congr 1; ext c; simp
      -- Bound each term `(f τ - f (swap (τ k) c * τ))`:
      -- zero if `c ∈ prefixSet τ j`; otherwise bounded by two edge drops from `U = (prefixSet τ j).erase (τ k)`.
      have hterm_bound : ∀ (τ : Equiv.Perm (Fin m)) (c : Fin m),
          c ∉ prefixSet τ k →
          excessR R (f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ)) ≤
          if c ∉ prefixSet τ j then
            excessR (R / 2) ((h ((prefixSet τ j).erase (τ ⟨k, hkm⟩)) - h (prefixSet τ j) : ℤ) : ℝ) +
            excessR (R / 2) ((h ((prefixSet τ j).erase (τ ⟨k, hkm⟩)) -
              h (insert c ((prefixSet τ j).erase (τ ⟨k, hkm⟩))) : ℤ) : ℝ)
          else 0 := by
        intro τ c hc_notk
        have htk_mem : τ ⟨k, hkm⟩ ∈ prefixSet τ j :=
          Finset.mem_image.mpr ⟨⟨k, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, rfl⟩
        by_cases hc_j : c ∈ prefixSet τ j
        · simp only [hc_j, not_true_eq_false, ↓reduceIte]
          have hsame : prefixSet (Equiv.swap (τ ⟨k, hkm⟩) c * τ) j = prefixSet τ j := by
            ext x
            simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.Perm.mul_apply]
            constructor
            · rintro ⟨i, hi, rfl⟩
              by_cases h1 : τ i = τ ⟨k, hkm⟩
              · rw [h1, Equiv.swap_apply_left]
                obtain ⟨i', hi', hieq⟩ := Finset.mem_image.mp hc_j
                exact ⟨i', (Finset.mem_filter.mp hi').2, hieq⟩
              · by_cases h2 : τ i = c
                · rw [h2, Equiv.swap_apply_right]
                  exact ⟨⟨k, hkm⟩, hkj, rfl⟩
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ⟨i, hi, rfl⟩
            · rintro ⟨i, hi, rfl⟩
              by_cases h1 : τ i = τ ⟨k, hkm⟩
              · rw [h1]
                obtain ⟨i', hi', hieq⟩ := Finset.mem_image.mp hc_j
                exact ⟨i', (Finset.mem_filter.mp hi').2, by rw [hieq, Equiv.swap_apply_right]⟩
              · by_cases h2 : τ i = c
                · rw [h2]
                  exact ⟨⟨k, hkm⟩, hkj, Equiv.swap_apply_left _ _⟩
                · exact ⟨i, hi, Equiv.swap_apply_of_ne_of_ne h1 h2⟩
          simp [f, hsame, excessR, show 0 ≤ R from hR.le]
        · simp only [hc_j, not_false_eq_true, ↓reduceIte]
          let U := (prefixSet τ j).erase (τ ⟨k, hkm⟩)
          have hset_eq : prefixSet (Equiv.swap (τ ⟨k, hkm⟩) c * τ) j = insert c U := by
            ext x
            simp only [U, prefixSet, Finset.mem_insert, Finset.mem_erase, Finset.mem_image,
              Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
            constructor
            · rintro ⟨i, hi, rfl⟩
              by_cases h1 : τ i = τ ⟨k, hkm⟩
              · left; rw [h1, Equiv.swap_apply_left]
              · by_cases h2 : τ i = c
                · exfalso; exact hc_j (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, h2⟩)
                · right; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ⟨h1, i, hi, rfl⟩
            · rintro (rfl | ⟨hne, i, hi, rfl⟩)
              · exact ⟨⟨k, hkm⟩, hkj, Equiv.swap_apply_left _ _⟩
              · have hne2 : τ i ≠ c := fun heq =>
                  hc_j (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, heq⟩)
                exact ⟨i, hi, Equiv.swap_apply_of_ne_of_ne hne hne2⟩
          have h1 : h (prefixSet τ j) ≤ h U := hanti U _ (Finset.erase_subset _ _)
          have h2 : h (insert c U) ≤ h U := hanti U _ (Finset.subset_insert _ _)
          have hd1 : (0 : ℝ) ≤ ((h U - h (prefixSet τ j) : ℤ) : ℝ) := by exact_mod_cast (sub_nonneg.mpr h1)
          have hd2 : (0 : ℝ) ≤ ((h U - h (insert c U) : ℤ) : ℝ) := by exact_mod_cast (sub_nonneg.mpr h2)
          have habs : |f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ)| ≤
              ((h U - h (prefixSet τ j) : ℤ) : ℝ) + ((h U - h (insert c U) : ℤ) : ℝ) := by
            dsimp [f]; rw [hset_eq]
            have h1r : (h (prefixSet τ j) : ℝ) ≤ (h U : ℝ) := by exact_mod_cast h1
            have h2r : (h (insert c U) : ℝ) ≤ (h U : ℝ) := by exact_mod_cast h2
            rw [abs_le]; constructor <;> push_cast <;> linarith
          exact (excessR_abs_le_of_le habs).trans (excessR_add_le R _ _ hd1 hd2)
      -- Symmetry: for each `c ∉ prefixSet τ j`, both terms have sum `m! * edgeExcess` when summed over τ!
      have hedge_sum1 :
          ∑ τ : Equiv.Perm (Fin m), ∑ c ∈ (prefixSet τ j)ᶜ,
            excessR (R / 2) ((h ((prefixSet τ j).erase (τ ⟨k, hkm⟩)) - h (prefixSet τ j) : ℤ) : ℝ) =
          ((m - j : ℕ) : ℝ) * (m.factorial : ℝ) * edgeExcess := by
        have hconst_c : ∀ τ : Equiv.Perm (Fin m),
            ∑ c ∈ (prefixSet τ j)ᶜ,
              excessR (R / 2) ((h ((prefixSet τ j).erase (τ ⟨k, hkm⟩)) - h (prefixSet τ j) : ℤ) : ℝ) =
            ((m - j : ℕ) : ℝ) *
              excessR (R / 2) ((h ((prefixSet τ j).erase (τ ⟨k, hkm⟩)) - h (prefixSet τ j) : ℤ) : ℝ) := by
          intro τ
          rw [Finset.sum_const, Finset.card_compl, card_prefixSet τ hj, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.sum_congr rfl (fun τ _ => hconst_c τ), ← Finset.mul_sum]
        have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
        dsimp [edgeExcess]; simp only [hj_pos, ↓reduceDIte, if_true]
        rw [show ((m - j : ℕ) : ℝ) * (m.factorial : ℝ) *
            ((∑ σ, excessR (R / 2) ↑(h (prefixSet σ (j - 1)) - h (prefixSet σ j))) / (m.factorial : ℝ)) =
            ((m - j : ℕ) : ℝ) * ∑ σ, excessR (R / 2) ↑(h (prefixSet σ (j - 1)) - h (prefixSet σ j))
            by field_simp [hfac_pos.ne']]
        congr 1
        let sw := Equiv.swap (⟨k, hkm⟩ : Fin m) ⟨j - 1, by omega⟩
        refine Finset.sum_bij (fun τ _ => τ * sw) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => mul_right_cancel h)
          (fun τ _ => ⟨τ * sw, Finset.mem_univ _, by simp [sw, mul_assoc]⟩) ?_
        intro τ _
        have hset_same : prefixSet (τ * sw) j = prefixSet τ j := by
          ext x; simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.Perm.mul_apply]
          constructor
          · rintro ⟨i, hi, rfl⟩
            refine ⟨sw i, ?_, rfl⟩
            by_cases h1 : i = ⟨k, hkm⟩
            · subst h1; simp [sw]; omega
            · by_cases h2 : i = ⟨j - 1, by omega⟩
              · rw [h2]; simp [sw]
                have hne_kj : k ≠ j - 1 := fun h => h1 (by rw [h2]; ext; exact h.symm)
                omega
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
          · rintro ⟨i, hi, rfl⟩
            refine ⟨sw i, ?_, by simp [sw]⟩
            by_cases h1 : i = ⟨k, hkm⟩
            · subst h1; simp [sw]; omega
            · by_cases h2 : i = ⟨j - 1, by omega⟩
              · rw [h2]; simp [sw]
                have hne_kj : k ≠ j - 1 := fun h => h1 (by rw [h2]; ext; exact h.symm)
                omega
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
        have herase_eq : (prefixSet τ j).erase (τ ⟨k, hkm⟩) = prefixSet (τ * sw) (j - 1) := by
          ext x; simp only [prefixSet, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
          constructor
          · rintro ⟨hne, i, hi, rfl⟩
            refine ⟨sw i, ?_, by simp [sw]⟩
            by_cases h1 : i = ⟨k, hkm⟩
            · exact (hne (by rw [h1])).elim
            · by_cases h2 : i = ⟨j - 1, by omega⟩
              · rw [h2]; simp [sw]
                have hne_kj : k ≠ j - 1 := fun h => h1 (by rw [h2]; ext; exact h.symm)
                omega
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                have hne_j : i.val ≠ j - 1 := fun h => h2 (Fin.ext h)
                have hne_k : i.val ≠ k := fun h => h1 (Fin.ext h)
                omega
          · rintro ⟨i, hi, rfl⟩
            have hne : τ (sw i) ≠ τ ⟨k, hkm⟩ := by
              intro heq
              have := sw.injective (by simpa [sw] using τ.injective heq : sw i = sw ⟨j - 1, by omega⟩)
              have := congrArg Fin.val this; dsimp at this; omega
            refine ⟨hne, sw i, ?_, rfl⟩
            by_cases h1 : i = ⟨k, hkm⟩
            · rw [h1]; simp [sw]; omega
            · by_cases h2 : i = ⟨j - 1, by omega⟩
              · rw [h2]; simp [sw]
                have hne_kj : k ≠ j - 1 := fun h => h1 (by rw [h2]; ext; exact h.symm)
                omega
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                have hne_j : i.val ≠ j - 1 := fun h => h2 (Fin.ext h)
                have hne_k : i.val ≠ k := fun h => h1 (Fin.ext h)
                omega
        rw [herase_eq, ← hset_same]
      have hedge_sum2 :
          ∑ τ : Equiv.Perm (Fin m), ∑ c ∈ (prefixSet τ j)ᶜ,
            excessR (R / 2) ((h ((prefixSet τ j).erase (τ ⟨k, hkm⟩)) -
              h (insert c ((prefixSet τ j).erase (τ ⟨k, hkm⟩))) : ℤ) : ℝ) =
          ∑ τ : Equiv.Perm (Fin m), ∑ c ∈ (prefixSet τ j)ᶜ,
            excessR (R / 2) ((h ((prefixSet τ j).erase (τ ⟨k, hkm⟩)) - h (prefixSet τ j) : ℤ) : ℝ) := by
        have hL := Finset.sum_sigma (Finset.univ : Finset (Equiv.Perm (Fin m)))
          (fun τ => (prefixSet τ j)ᶜ)
          (fun p => excessR (R / 2) ((h ((prefixSet p.1 j).erase (p.1 ⟨k, hkm⟩)) -
            h (insert p.2 ((prefixSet p.1 j).erase (p.1 ⟨k, hkm⟩))) : ℤ) : ℝ))
        have hR := Finset.sum_sigma (Finset.univ : Finset (Equiv.Perm (Fin m)))
          (fun τ => (prefixSet τ j)ᶜ)
          (fun p => excessR (R / 2) ((h ((prefixSet p.1 j).erase (p.1 ⟨k, hkm⟩)) -
            h (prefixSet p.1 j) : ℤ) : ℝ))
        rw [← hL, ← hR]
        refine Finset.sum_bij
          (fun p _ => ⟨Equiv.swap (p.1 ⟨k, hkm⟩) p.2 * p.1, p.1 ⟨k, hkm⟩⟩)
          ?_ ?_ ?_ ?_
        · intro ⟨τ, c⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_compl, true_and] at hp ⊢
          intro hmem
          obtain ⟨i, hi, hieq⟩ := Finset.mem_image.mp hmem
          have hilt := (Finset.mem_filter.mp hi).2
          simp only [Equiv.Perm.mul_apply] at hieq
          by_cases h1 : τ i = τ ⟨k, hkm⟩
          · rw [h1, Equiv.swap_apply_left] at hieq
            exact hp (hieq ▸ Finset.mem_image.mpr ⟨⟨k, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, rfl⟩)
          · by_cases h2 : τ i = c
            · exact hp (h2 ▸ Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩, rfl⟩)
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hieq
              exact h1 hieq
        · intro ⟨τ₁, c₁⟩ hp₁ ⟨τ₂, c₂⟩ hp₂ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          obtain ⟨hperm, hval⟩ := heq
          have hval1 : (Equiv.swap (τ₁ ⟨k, hkm⟩) c₁ * τ₁) ⟨k, hkm⟩ = c₁ := by
            simp [Equiv.Perm.mul_apply]
          have hval2 : (Equiv.swap (τ₂ ⟨k, hkm⟩) c₂ * τ₂) ⟨k, hkm⟩ = c₂ := by
            simp [Equiv.Perm.mul_apply]
          have hceq : c₁ = c₂ := by rw [← hval1, ← hval2, hperm]
          subst hceq
          rw [← hval] at hperm
          have hτeq : τ₁ = τ₂ := by
            have := congrArg (fun p => Equiv.swap (τ₁ ⟨k, hkm⟩) c₁ * p) hperm
            simpa [← mul_assoc] using this
          subst hτeq; rfl
        · intro ⟨τ', c'⟩ hp'
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_compl, true_and] at hp'
          refine ⟨⟨Equiv.swap c' (τ' ⟨k, hkm⟩) * τ', τ' ⟨k, hkm⟩⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_compl, true_and]
            intro hmem
            obtain ⟨i, hi, hieq⟩ := Finset.mem_image.mp hmem
            have hilt := (Finset.mem_filter.mp hi).2
            simp only [Equiv.Perm.mul_apply] at hieq
            by_cases h1 : τ' i = c'
            · exact hp' (h1 ▸ Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩, rfl⟩)
            · by_cases h2 : τ' i = τ' ⟨k, hkm⟩
              · rw [h2, Equiv.swap_apply_right] at hieq
                exact hp' (hieq ▸ Finset.mem_image.mpr ⟨⟨k, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, rfl⟩)
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hieq
                exact h2 hieq
          · simp only [Sigma.mk.inj_iff, heq_eq_eq]
            refine ⟨?_, by simp [Equiv.Perm.mul_apply]⟩
            simp [Equiv.Perm.mul_apply, Equiv.swap_comm, ← mul_assoc]
        · intro ⟨τ, c⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_compl, true_and] at hp
          let U := (prefixSet τ j).erase (τ ⟨k, hkm⟩)
          have hset_eq : prefixSet (Equiv.swap (τ ⟨k, hkm⟩) c * τ) j = insert c U := by
            ext x
            simp only [U, prefixSet, Finset.mem_insert, Finset.mem_erase, Finset.mem_image,
              Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
            constructor
            · rintro ⟨i, hi, rfl⟩
              by_cases h1 : τ i = τ ⟨k, hkm⟩
              · left; rw [h1, Equiv.swap_apply_left]
              · by_cases h2 : τ i = c
                · exfalso; exact hp (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, h2⟩)
                · right; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ⟨h1, i, hi, rfl⟩
            · rintro (rfl | ⟨hne, i, hi, rfl⟩)
              · exact ⟨⟨k, hkm⟩, hkj, Equiv.swap_apply_left _ _⟩
              · have hne2 : τ i ≠ c := fun heq =>
                  hp (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, heq⟩)
                exact ⟨i, hi, Equiv.swap_apply_of_ne_of_ne hne hne2⟩
          have herase : (insert c U).erase c = U := by
            apply Finset.erase_insert
            intro hcU
            exact hp (Finset.mem_of_mem_erase hcU)
          simp only [hset_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left, herase, U]
      have hmj_le : ((m - j : ℕ) : ℝ) ≤ ((m - k : ℕ) : ℝ) := by exact_mod_cast (by omega : m - j ≤ m - k)
      have hcomb : ∑ σ : Equiv.Perm (Fin m), excessR R (Z k σ) ≤ 2 * (m.factorial : ℝ) * edgeExcess := by
        calc ∑ σ, excessR R (Z k σ)
            ≤ (∑ τ, ∑ c ∈ (prefixSet τ k)ᶜ, excessR R (f τ - f (Equiv.swap (τ ⟨k, hkm⟩) c * τ))) /
                ((m - k : ℕ) : ℝ) := hsum_pw
          _ ≤ (∑ τ, ∑ c ∈ (prefixSet τ k)ᶜ,
                if c ∉ prefixSet τ j then
                  excessR (R / 2) ((h ((prefixSet τ j).erase (τ ⟨k, hkm⟩)) - h (prefixSet τ j) : ℤ) : ℝ) +
                  excessR (R / 2) ((h ((prefixSet τ j).erase (τ ⟨k, hkm⟩)) -
                    h (insert c ((prefixSet τ j).erase (τ ⟨k, hkm⟩))) : ℤ) : ℝ)
                else 0) / ((m - k : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum (fun τ _ =>
                Finset.sum_le_sum (fun c hc => hterm_bound τ c (Finset.mem_compl.mp hc)))) hmk_pos.le
          _ = (∑ τ, ∑ c ∈ (prefixSet τ j)ᶜ,
                (excessR (R / 2) ((h ((prefixSet τ j).erase (τ ⟨k, hkm⟩)) - h (prefixSet τ j) : ℤ) : ℝ) +
                 excessR (R / 2) ((h ((prefixSet τ j).erase (τ ⟨k, hkm⟩)) -
                   h (insert c ((prefixSet τ j).erase (τ ⟨k, hkm⟩))) : ℤ) : ℝ))) / ((m - k : ℕ) : ℝ) := by
              congr 1; congr 1; funext τ
              rw [← Finset.sum_filter]
              congr 1; ext c
              simp only [Finset.mem_filter, Finset.mem_compl]
              constructor
              · exact And.right
              · intro hc
                refine ⟨fun hck => hc ?_, hc⟩
                obtain ⟨i, hi, hieq⟩ := Finset.mem_image.mp hck
                exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hi).2 hkj⟩, hieq⟩
          _ = (2 * (((m - j : ℕ) : ℝ) * (m.factorial : ℝ) * edgeExcess)) / ((m - k : ℕ) : ℝ) := by
              congr 1
              have hsplit : ∑ τ : Equiv.Perm (Fin m), ∑ c ∈ (prefixSet τ j)ᶜ,
                  (excessR (R / 2) ((h ((prefixSet τ j).erase (τ ⟨k, hkm⟩)) - h (prefixSet τ j) : ℤ) : ℝ) +
                   excessR (R / 2) ((h ((prefixSet τ j).erase (τ ⟨k, hkm⟩)) -
                     h (insert c ((prefixSet τ j).erase (τ ⟨k, hkm⟩))) : ℤ) : ℝ)) =
                  (∑ τ, ∑ c ∈ (prefixSet τ j)ᶜ,
                    excessR (R / 2) ((h ((prefixSet τ j).erase (τ ⟨k, hkm⟩)) - h (prefixSet τ j) : ℤ) : ℝ)) +
                  (∑ τ, ∑ c ∈ (prefixSet τ j)ᶜ,
                    excessR (R / 2) ((h ((prefixSet τ j).erase (τ ⟨k, hkm⟩)) -
                      h (insert c ((prefixSet τ j).erase (τ ⟨k, hkm⟩))) : ℤ) : ℝ)) := by
                simp_rw [Finset.sum_add_distrib]
              rw [hsplit, hedge_sum2, hedge_sum1]; ring
          _ ≤ (2 * (((m - k : ℕ) : ℝ) * (m.factorial : ℝ) * edgeExcess)) / ((m - k : ℕ) : ℝ) := by
              apply div_le_div_of_nonneg_right _ hmk_pos.le
              have he_nn : 0 ≤ edgeExcess := by
                dsimp [edgeExcess]; simp only [hj_pos, ↓reduceDIte]
                exact div_nonneg (Finset.sum_nonneg (fun _ _ => excessR_nonneg _ _)) hfac_pos.le
              have hprod_nn : 0 ≤ (m.factorial : ℝ) * edgeExcess := mul_nonneg hfac_pos.le he_nn
              nlinarith
          _ = 2 * (m.factorial : ℝ) * edgeExcess := by field_simp [hmk_pos.ne']
      calc (∑ σ, excessR R (Z k σ)) / (m.factorial : ℝ)
          ≤ (2 * (m.factorial : ℝ) * edgeExcess) / (m.factorial : ℝ) :=
            div_le_div_of_nonneg_right hcomb hfac_pos.le
        _ = 2 * edgeExcess := by field_simp [hfac_pos.ne']
    -- Combine everything!
    have hS2_bound : (∑ σ : Equiv.Perm (Fin m), |∑ k ∈ Finset.range j, Z2 k σ|) / (m.factorial : ℝ)
        ≤ 4 * (m : ℝ) * edgeExcess := by
      calc (∑ σ, |∑ k ∈ Finset.range j, Z2 k σ|) / (m.factorial : ℝ)
          ≤ (∑ σ, ∑ k ∈ Finset.range j, |Z2 k σ|) / (m.factorial : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum (fun σ _ => Finset.abs_sum_le_sum_abs _ _)) hfac_pos.le
        _ = ∑ k ∈ Finset.range j, (∑ σ, |Z2 k σ|) / (m.factorial : ℝ) := by
            rw [Finset.sum_comm, Finset.sum_div]
        _ ≤ ∑ k ∈ Finset.range j, 2 * (∑ σ, excessR R (Z k σ)) / (m.factorial : ℝ) :=
            Finset.sum_le_sum (fun k hk => hZ2_k k hk)
        _ ≤ ∑ _k ∈ Finset.range j, 4 * edgeExcess := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            have := hZ_excess k hk
            linarith [show 2 * (∑ σ, excessR R (Z k σ)) / (m.factorial : ℝ) =
              2 * ((∑ σ, excessR R (Z k σ)) / (m.factorial : ℝ)) by ring]
        _ = (j : ℝ) * (4 * edgeExcess) := by simp
        _ ≤ (m : ℝ) * (4 * edgeExcess) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hj)
            dsimp [edgeExcess]; simp only [hj_pos, ↓reduceDIte]
            exact mul_nonneg (by norm_num)
              (div_nonneg (Finset.sum_nonneg (fun _ _ => excessR_nonneg _ _)) hfac_pos.le)
        _ = 4 * (m : ℝ) * edgeExcess := by ring
    calc (∑ σ, |f σ - u|) / (m.factorial : ℝ)
        = (∑ σ, |(∑ k ∈ Finset.range j, Z1 k σ) + (∑ k ∈ Finset.range j, Z2 k σ)|) / (m.factorial : ℝ) := by
          congr 2; funext σ; rw [htele σ, ← Finset.sum_add_distrib]
          congr 2; funext k; exact hZ_split k σ
      _ ≤ (∑ σ, (|∑ k ∈ Finset.range j, Z1 k σ| + |∑ k ∈ Finset.range j, Z2 k σ|)) / (m.factorial : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum (fun σ _ => abs_add_le _ _)) hfac_pos.le
      _ = (∑ σ, |∑ k ∈ Finset.range j, Z1 k σ|) / (m.factorial : ℝ) +
          (∑ σ, |∑ k ∈ Finset.range j, Z2 k σ|) / (m.factorial : ℝ) := by
          rw [Finset.sum_add_distrib, add_div]
      _ ≤ 2 * R * Real.sqrt m + 4 * (m : ℝ) * edgeExcess := add_le_add hS1_bound hS2_bound

end PosetConvergence
