import WeightedGraphDegree.Defs

open scoped BigOperators
open MvPolynomial

namespace WeightedGraphDegree

/-- Cyclic shift by `+1` on `Fin h` (for `h > 0`). -/
private def finNext (h : ℕ) [NeZero h] : Equiv.Perm (Fin h) :=
  Equiv.addRight (1 : Fin h)

private lemma pow_finNext_val {h : ℕ} [NeZero h] {γ : ℂ} (hγ : γ ^ h = 1) (a : Fin h) :
    γ ^ ((finNext h a).val) = γ * γ ^ a.val := by
  change γ ^ ((a + 1 : Fin h).val) = γ * γ ^ a.val
  have hlt : a.val < h := a.isLt
  have hpos : 0 < h := NeZero.pos h
  by_cases hlast : a.val + 1 < h
  · have hval : (a + 1 : Fin h).val = a.val + 1 := by
      change (a.val + 1 % h) % h = a.val + 1
      by_cases h1 : h = 1
      · omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 < h), Nat.mod_eq_of_lt hlast]
    rw [hval, pow_succ']
  · have heq : a.val + 1 = h := by omega
    have hval : (a + 1 : Fin h).val = 0 := by
      change (a.val + 1 % h) % h = 0
      by_cases h1 : h = 1
      · subst h1; simp
      · rw [Nat.mod_eq_of_lt (by omega : 1 < h), heq, Nat.mod_self]
    rw [hval, pow_zero, ← pow_succ', heq, hγ]

/-- Unit-norm roots of unity satisfy `z * conj z = 1`. -/
private lemma mul_conj_of_pow_eq_one {z : ℂ} {k : ℕ} (hk : 0 < k) (hz : z ^ k = 1) :
    z * starRingEnd ℂ z = 1 := by
  have hnorm_pow : ‖z‖ ^ k = 1 := by
    rw [← norm_pow, hz, norm_one]
  have hnorm : ‖z‖ = 1 := by
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    have := (pow_eq_one_iff_of_nonneg hnn (Nat.ne_of_gt hk)).mp hnorm_pow
    exact this
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
  norm_num

/-- A complex number with `z * conj z = 1` and `z + conj z = 2` must equal `1`. -/
private lemma eq_one_of_mul_conj_add_conj {z : ℂ}
    (hmul : z * starRingEnd ℂ z = 1) (hadd : z + starRingEnd ℂ z = 2) :
    z = 1 := by
  have hsq : (z - 1) ^ 2 = 0 := by
    calc (z - 1) ^ 2 = z ^ 2 - 2 * z + 1 := by ring
      _ = z ^ 2 - (z + starRingEnd ℂ z) * z + z * starRingEnd ℂ z := by rw [hadd, hmul]
      _ = 0 := by ring
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Complex number `z + conj z = 2 * z.re`. -/
private lemma add_conj_eq_two_re (z : ℂ) :
    z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
  rw [Complex.add_conj]

/-- Evaluation of a monomial's variable product at `act X π`, cast to `ℂ`. -/
private noncomputable def monVal {n : ℕ} (X : Fin n × Fin n → ℝ)
    (d : (Fin n × Fin n) →₀ ℕ) (π : Equiv.Perm (Fin n)) : ℂ :=
  d.prod (fun e k => ((act X π e : ℝ) : ℂ) ^ k)

private lemma monVal_zero {n : ℕ} (X : Fin n × Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    monVal X 0 π = 1 := by
  simp [monVal]

private lemma monVal_add {n : ℕ} (X : Fin n × Fin n → ℝ)
    (d₁ d₂ : (Fin n × Fin n) →₀ ℕ) (π : Equiv.Perm (Fin n)) :
    monVal X (d₁ + d₂) π = monVal X d₁ π * monVal X d₂ π := by
  unfold monVal
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

private lemma monVal_single_one {n : ℕ} (X : Fin n × Fin n → ℝ)
    (e : Fin n × Fin n) (π : Equiv.Perm (Fin n)) :
    monVal X (Finsupp.single e 1) π = ((act X π e : ℝ) : ℂ) := by
  simp [monVal]

private lemma eval_monomial_cast {n : ℕ} (X : Fin n × Fin n → ℝ)
    (d : (Fin n × Fin n) →₀ ℕ) (c : ℝ) (π : Equiv.Perm (Fin n)) :
    ((eval (act X π) (monomial d c) : ℝ) : ℂ) = (c : ℂ) * monVal X d π := by
  rw [eval_monomial]
  push_cast
  congr 1
  unfold monVal Finsupp.prod
  push_cast
  rfl

/-- Lower-bound witness construction for `q = p + 1`, `p ≥ 1`, `p + q ≤ n`.
    There exists a pair of non-conjugate real symmetric `n × n` matrices such that
    every symmetric-array-invariant real polynomial of total degree `< p * (p + 1)`
    takes the same value on both. -/
theorem lower_bound_pair (n p : ℕ) (hp : 1 ≤ p) (hpn : p + (p + 1) ≤ n) :
    let L := p * (p + 1)
    ∃ A B : Fin n × Fin n → ℝ,
      IsSymm A ∧ IsSymm B ∧ NonConjugate A B ∧
      ∀ P : MvPolynomial (Fin n × Fin n) ℝ,
        IsSymmInvariant P → P.totalDegree < L → eval A P = eval B P := by
  classical
  set q := p + 1 with hq_def
  set L := p * q with hL_def
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hL_pos : 0 < L := Nat.mul_pos hp_pos hq_pos
  have : NeZero p := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  -- Primitive 2L-th root of unity ζ and ω = ζ^2
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * L : ℕ))
  have hζ : IsPrimitiveRoot ζ (2 * L) := Complex.isPrimitiveRoot_exp (2 * L) (by omega)
  let ω : ℂ := ζ ^ 2
  have hζ_pow : ζ ^ (2 * L) = 1 := hζ.pow_eq_one
  have hζ_L_ne : ζ ^ L ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hL_pos.ne' (by omega)
  have hω_pow : ω ^ L = 1 := by
    change (ζ ^ 2) ^ L = 1
    rw [← pow_mul]
    exact hζ_pow
  have hζ_mul_conj : ζ * starRingEnd ℂ ζ = 1 := mul_conj_of_pow_eq_one (by omega) hζ_pow
  have hω_mul_conj : ω * starRingEnd ℂ ω = 1 := mul_conj_of_pow_eq_one hL_pos hω_pow
  have hω_inj : ∀ a b : ℕ, a < L → b < L → ω ^ a = ω ^ b → a = b := by
    intro a b ha hb heq
    have hpow : ζ ^ (2 * a) = ζ ^ (2 * b) := by
      simpa only [ω, ← pow_mul] using heq
    have h2 : 2 * a = 2 * b := hζ.pow_inj (by omega) (by omega) hpow
    omega
  -- Vertex model: Fin p ⊕ Fin q ⊕ Fin (n - (p + q))
  let r := n - (p + q)
  let V := Fin p ⊕ (Fin q ⊕ Fin r)
  have hcard : Fintype.card (Fin n) = Fintype.card V := by
    simp only [V, Fintype.card_fin, Fintype.card_sum]
    omega
  let e : Fin n ≃ V := Fintype.equivOfCardEq hcard
  let σV : Equiv.Perm V :=
    Equiv.sumCongr (finNext p) (Equiv.sumCongr (finNext q) (Equiv.refl (Fin r)))
  let σ : Equiv.Perm (Fin n) := e.trans (σV.trans e.symm)
  have heσ : ∀ i : Fin n, e (σ i) = σV (e i) := by
    intro i
    simp [σ]
  -- Block weights α = ω^q, β = conj(ω^p)
  let α : ℂ := ω ^ q
  let β : ℂ := starRingEnd ℂ (ω ^ p)
  have hα_p : α ^ p = 1 := by
    change (ω ^ q) ^ p = 1
    rw [← pow_mul, mul_comm, ← hL_def, hω_pow]
  have hβ_q : β ^ q = 1 := by
    change (starRingEnd ℂ (ω ^ p)) ^ q = 1
    rw [← map_pow, ← pow_mul, ← hL_def, hω_pow, map_one]
  have hα_L : α ^ L = 1 := by
    rw [hL_def, pow_mul, hα_p, one_pow]
  have hβ_L : β ^ L = 1 := by
    rw [hL_def, mul_comm, pow_mul, hβ_q, one_pow]
  have hαβ : α * β = ω := by
    have hωp : ω ^ p * starRingEnd ℂ (ω ^ p) = 1 := by
      rw [map_pow, ← mul_pow, hω_mul_conj, one_pow]
    calc α * β = ω ^ (p + 1) * starRingEnd ℂ (ω ^ p) := rfl
      _ = ω * (ω ^ p * starRingEnd ℂ (ω ^ p)) := by rw [pow_succ']; ring
      _ = ω := by rw [hωp, mul_one]
  -- Complex symmetric array ZV on V and Z on Fin n
  let ZV : V × V → ℂ := fun uv =>
    match uv.1, uv.2 with
    | Sum.inl a, Sum.inr (Sum.inl b) => α ^ a.val * β ^ b.val
    | Sum.inr (Sum.inl b), Sum.inl a => α ^ a.val * β ^ b.val
    | _, _ => 0
  let Z : Fin n × Fin n → ℂ := fun ij => ZV (e ij.1, e ij.2)
  have hZ_symm : IsSymm Z := by
    intro i j
    simp only [Z, ZV]
    cases e i with
    | inl a => cases e j with
      | inl _ => rfl
      | inr y => cases y <;> rfl
    | inr x => cases x with
      | inl b => cases e j with
        | inl _ => rfl
        | inr y => cases y <;> rfl
      | inr _ => cases e j with
        | inl _ => rfl
        | inr y => cases y <;> rfl
  have hZ_shift : ∀ i j : Fin n, Z (σ i, σ j) = ω * Z (i, j) := by
    intro i j
    simp only [Z, heσ]
    have hσ_inl : ∀ a : Fin p, σV (Sum.inl a) = Sum.inl (finNext p a) := fun _ => rfl
    have hσ_inr_inl : ∀ b : Fin q, σV (Sum.inr (Sum.inl b)) = Sum.inr (Sum.inl (finNext q b)) :=
      fun _ => rfl
    have hσ_inr_inr : ∀ c : Fin r, σV (Sum.inr (Sum.inr c)) = Sum.inr (Sum.inr c) := fun _ => rfl
    cases e i with
    | inl a => cases e j with
      | inl _ => simp only [hσ_inl, ZV]; ring
      | inr y => cases y with
        | inl b =>
          simp only [hσ_inl, hσ_inr_inl, ZV]
          rw [pow_finNext_val hα_p a, pow_finNext_val hβ_q b]
          calc α * α ^ a.val * (β * β ^ b.val) = (α * β) * (α ^ a.val * β ^ b.val) := by ring
            _ = ω * (α ^ a.val * β ^ b.val) := by rw [hαβ]
        | inr _ => simp only [hσ_inl, hσ_inr_inr, ZV]; ring
    | inr x => cases x with
      | inl b => cases e j with
        | inl a =>
          simp only [hσ_inl, hσ_inr_inl, ZV]
          rw [pow_finNext_val hα_p a, pow_finNext_val hβ_q b]
          calc α * α ^ a.val * (β * β ^ b.val) = (α * β) * (α ^ a.val * β ^ b.val) := by ring
            _ = ω * (α ^ a.val * β ^ b.val) := by rw [hαβ]
        | inr y => cases y <;> (simp only [hσ_inr_inl, hσ_inr_inr, ZV]; ring)
      | inr _ => cases e j with
        | inl _ => simp only [hσ_inl, hσ_inr_inr, ZV]; ring
        | inr y => cases y <;> (simp only [hσ_inr_inl, hσ_inr_inr, ZV]; ring)
  have hZ_pow : ∀ i j : Fin n, Z (i, j) = 0 ∨ Z (i, j) ^ L = 1 := by
    intro i j
    simp only [Z, ZV]
    cases e i with
    | inl a => cases e j with
      | inl _ => left; rfl
      | inr y => cases y with
        | inl b =>
          right
          rw [mul_pow, ← pow_mul, mul_comm a.val L, pow_mul, hα_L, one_pow,
              ← pow_mul, mul_comm b.val L, pow_mul, hβ_L, one_pow, mul_one]
        | inr _ => left; rfl
    | inr x => cases x with
      | inl b => cases e j with
        | inl a =>
          right
          rw [mul_pow, ← pow_mul, mul_comm a.val L, pow_mul, hα_L, one_pow,
              ← pow_mul, mul_comm b.val L, pow_mul, hβ_L, one_pow, mul_one]
        | inr y => cases y <;> (left; rfl)
      | inr _ => cases e j with
        | inl _ => left; rfl
        | inr y => cases y <;> (left; rfl)
  -- Real symmetric matrices A and B
  let A : Fin n × Fin n → ℝ := fun ij => 2 * (Z ij).re
  let B : Fin n × Fin n → ℝ := fun ij => 2 * (ζ * Z ij).re
  have hA_symm : IsSymm A := fun i j => by simp [A, hZ_symm i j]
  have hB_symm : IsSymm B := fun i j => by simp [B, hZ_symm i j]
  have hA_cast : ∀ ij, ((A ij : ℝ) : ℂ) = Z ij + starRingEnd ℂ (Z ij) :=
    fun ij => (add_conj_eq_two_re (Z ij)).symm
  have hB_cast : ∀ ij, ((B ij : ℝ) : ℂ) = ζ * Z ij + starRingEnd ℂ ζ * starRingEnd ℂ (Z ij) := by
    intro ij
    rw [show ((B ij : ℝ) : ℂ) = ζ * Z ij + starRingEnd ℂ (ζ * Z ij) from
      (add_conj_eq_two_re (ζ * Z ij)).symm, map_mul]
  -- Nonconjugacy: A has an entry equal to 2, B has none
  have hnc : NonConjugate A B := by
    intro τ hEq
    let i₀ : Fin n := e.symm (Sum.inl ⟨0, hp_pos⟩)
    let j₀ : Fin n := e.symm (Sum.inr (Sum.inl ⟨0, hq_pos⟩))
    have hA2 : A (i₀, j₀) = 2 := by
      simp [A, Z, i₀, j₀, ZV]
    have hB2 : B (τ i₀, τ j₀) = 2 := by
      have := congr_fun hEq (i₀, j₀)
      simpa [act, hA2] using this.symm
    rcases hZ_pow (τ i₀) (τ j₀) with h0 | hpow1
    · simp [B, h0] at hB2
    · set z : ℂ := ζ * Z (τ i₀, τ j₀)
      have hz_2L : z ^ (2 * L) = 1 := by
        rw [mul_pow, hζ_pow, mul_comm 2 L, pow_mul, hpow1, one_pow, mul_one]
      have hz_mul : z * starRingEnd ℂ z = 1 := mul_conj_of_pow_eq_one (by omega) hz_2L
      have hz_add : z + starRingEnd ℂ z = 2 := by
        have := add_conj_eq_two_re z
        rw [this]
        have hB2' : 2 * z.re = 2 := by simpa [B, z] using hB2
        rw [hB2']
        norm_num
      have hz1 : z = 1 := eq_one_of_mul_conj_add_conj hz_mul hz_add
      have hζL1 : ζ ^ L = 1 := by
        calc ζ ^ L = ζ ^ L * Z (τ i₀, τ j₀) ^ L := by rw [hpow1, mul_one]
          _ = z ^ L := by rw [← mul_pow]
          _ = 1 := by rw [hz1, one_pow]
      exact hζ_L_ne hζL1
  -- Averaging lemma by induction on monomial size d.sum (fun _ k => k)
  let lam (a b : ℕ) : ℂ := ω ^ a * (starRingEnd ℂ ω) ^ b
  let mu (a b : ℕ) : ℂ := ζ ^ a * (starRingEnd ℂ ζ) ^ b
  have havg_mon :
      ∀ m : ℕ, ∀ d : (Fin n × Fin n) →₀ ℕ, d.sum (fun _ k => k) = m →
        ∀ a b : ℕ, ∀ f : Equiv.Perm (Fin n) → ℂ,
          a + b + m < L →
          (∀ π : Equiv.Perm (Fin n), f (σ * π) = lam a b * f π) →
          ∑ π : Equiv.Perm (Fin n), f π * monVal A d π =
            mu a b * ∑ π : Equiv.Perm (Fin n), f π * monVal B d π := by
    intro m
    induction m with
    | zero =>
      intro d hd a b f hdeg htrans
      have hd0 : d = 0 := by
        ext e'
        by_contra hne
        have hmem : e' ∈ d.support := Finsupp.mem_support_iff.mpr hne
        have hle : d e' ≤ d.sum (fun _ k => k) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        have hpos' : 0 < d e' := Nat.pos_of_ne_zero (by simpa using hne)
        omega
      subst hd0
      simp only [monVal_zero, mul_one]
      set S : ℂ := ∑ π : Equiv.Perm (Fin n), f π with hS_def
      have hS_inv : S = lam a b * S := by
        calc S = ∑ π : Equiv.Perm (Fin n), f (σ * π) :=
              (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)).symm
          _ = ∑ π : Equiv.Perm (Fin n), lam a b * f π :=
              Finset.sum_congr rfl (fun π _ => htrans π)
          _ = lam a b * S := by rw [← Finset.mul_sum]
      by_cases hS0 : S = 0
      · simp [hS0]
      · have hlam1 : lam a b = 1 := by
          have : (lam a b - 1) * S = 0 := by linear_combination -hS_inv
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hS0)
        have hωeq : ω ^ a = ω ^ b := by
          have h1 : lam a b * ω ^ b = ω ^ b := by rw [hlam1, one_mul]
          have h2 : lam a b * ω ^ b = ω ^ a := by
            calc ω ^ a * (starRingEnd ℂ ω) ^ b * ω ^ b
                = ω ^ a * (ω * starRingEnd ℂ ω) ^ b := by rw [mul_pow]; ring
              _ = ω ^ a := by rw [hω_mul_conj, one_pow, mul_one]
          exact h2.symm.trans h1
        have hab : a = b := hω_inj a b (by omega) (by omega) hωeq
        subst hab
        have hmu1 : mu a a = 1 := by
          change ζ ^ a * (starRingEnd ℂ ζ) ^ a = 1
          rw [← mul_pow, hζ_mul_conj, one_pow]
        rw [hmu1, one_mul]
    | succ m ih =>
      intro d hd a b f hdeg htrans
      have hne : d.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have : d.sum (fun _ k => k) = 0 := by simp [Finsupp.sum, hemp]
        omega
      obtain ⟨e₀, he₀⟩ := hne
      have hpos : 0 < d e₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he₀)
      let d' : (Fin n × Fin n) →₀ ℕ := d - Finsupp.single e₀ 1
      have hd_eq : Finsupp.single e₀ 1 + d' = d := by
        ext x
        simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hx : x = e₀
        · subst hx; simp [Nat.add_sub_of_le (by omega : 1 ≤ d x)]
        · simp [Finsupp.single_eq_of_ne hx]
      have hd'_sum : d'.sum (fun _ k => k) = m := by
        have hsum_add : (Finsupp.single e₀ 1 + d').sum (fun _ k => k) =
            (Finsupp.single e₀ 1).sum (fun _ k => k) + d'.sum (fun _ k => k) :=
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        rw [hd_eq, hd] at hsum_add
        simp only [Finsupp.sum_single_index] at hsum_add
        omega
      let H : Equiv.Perm (Fin n) → ℂ := fun π => Z (π e₀.1, π e₀.2)
      have hH_shift : ∀ π, H (σ * π) = ω * H π := fun π => hZ_shift (π e₀.1) (π e₀.2)
      have hHc_shift : ∀ π, starRingEnd ℂ (H (σ * π)) = starRingEnd ℂ ω * starRingEnd ℂ (H π) := by
        intro π; rw [hH_shift, map_mul]
      have ih1 := ih d' hd'_sum (a + 1) b (fun π => f π * H π) (by omega) (fun π => by
        rw [htrans π, hH_shift π]
        simp only [lam, pow_succ]
        ring)
      have ih2 := ih d' hd'_sum a (b + 1) (fun π => f π * starRingEnd ℂ (H π)) (by omega) (fun π => by
        rw [htrans π, hHc_shift π]
        simp only [lam, pow_succ]
        ring)
      have hLHS : ∑ π : Equiv.Perm (Fin n), f π * monVal A d π =
          (∑ π, (f π * H π) * monVal A d' π) +
          (∑ π, (f π * starRingEnd ℂ (H π)) * monVal A d' π) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun π _ => ?_)
        rw [← hd_eq, monVal_add, monVal_single_one]
        change f π * (((A (π e₀.1, π e₀.2) : ℝ) : ℂ) * monVal A d' π) = _
        rw [hA_cast]
        simp only [H]
        ring
      have hRHS : mu a b * ∑ π : Equiv.Perm (Fin n), f π * monVal B d π =
          mu (a + 1) b * (∑ π, (f π * H π) * monVal B d' π) +
          mu a (b + 1) * (∑ π, (f π * starRingEnd ℂ (H π)) * monVal B d' π) := by
        simp only [mu, pow_succ]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun π _ => ?_)
        rw [← hd_eq, monVal_add, monVal_single_one]
        change _ * (f π * (((B (π e₀.1, π e₀.2) : ℝ) : ℂ) * monVal B d' π)) = _
        rw [hB_cast]
        simp only [H]
        ring
      rw [hLHS, ih1, ih2, hRHS]
  -- Conclude equality of evaluation for every symmetric-invariant P of degree < L
  refine ⟨A, B, hA_symm, hB_symm, hnc, ?_⟩
  intro P hPinv hPdeg
  have hsum_eq_C :
      ∑ π : Equiv.Perm (Fin n), ((eval (act A π) P : ℝ) : ℂ) =
      ∑ π : Equiv.Perm (Fin n), ((eval (act B π) P : ℝ) : ℂ) := by
    have hexp : ∀ X : Fin n × Fin n → ℝ,
        ∑ π : Equiv.Perm (Fin n), ((eval (act X π) P : ℝ) : ℂ) =
        ∑ d ∈ P.support, ((P.coeff d : ℝ) : ℂ) *
          ∑ π : Equiv.Perm (Fin n), (1 : ℂ) * monVal X d π := by
      intro X
      have h1 : ∀ π : Equiv.Perm (Fin n),
          ((eval (act X π) P : ℝ) : ℂ) =
          ∑ d ∈ P.support, ((P.coeff d : ℝ) : ℂ) * monVal X d π := by
        intro π
        conv_lhs => rw [P.as_sum]
        rw [map_sum]
        push_cast
        refine Finset.sum_congr rfl (fun d _ => eval_monomial_cast X d (P.coeff d) π)
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      simp [Finset.mul_sum]
    rw [hexp A, hexp B]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd_lt : d.sum (fun _ k => k) < L := by
      have hle : d.sum (fun _ k => k) ≤ P.totalDegree := by
        rw [totalDegree]
        exact Finset.le_sup (f := fun s : (Fin n × Fin n) →₀ ℕ => s.sum fun _ e => e) hd
      omega
    have h := havg_mon (d.sum (fun _ k => k)) d rfl 0 0 (fun _ => 1) (by omega)
      (fun _ => by simp [lam])
    simp only [mu, pow_zero, mul_one] at h
    simpa only [one_mul] using congr_arg _ h
  have hsum_eq :
      ∑ π : Equiv.Perm (Fin n), eval (act A π) P =
      ∑ π : Equiv.Perm (Fin n), eval (act B π) P := by
    apply Complex.ofReal_injective
    push_cast
    exact hsum_eq_C
  have hA_sum : ∑ π : Equiv.Perm (Fin n), eval (act A π) P =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * eval A P := by
    have : ∀ π : Equiv.Perm (Fin n), eval (act A π) P = eval A P :=
      fun π => hPinv A hA_symm π
    simp [this]
  have hB_sum : ∑ π : Equiv.Perm (Fin n), eval (act B π) P =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * eval B P := by
    have : ∀ π : Equiv.Perm (Fin n), eval (act B π) P = eval B P :=
      fun π => hPinv B hB_symm π
    simp [this]
  rw [hA_sum, hB_sum] at hsum_eq
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  exact mul_left_cancel₀ (ne_of_gt hcard_pos) hsum_eq

/-- Lower bound on `Sep n d`: for `p ≥ 1`, `p + (p + 1) ≤ n`, `d < p * (p + 1)`, `¬ Sep n d`. -/
theorem not_sep_lower (n p : ℕ) (hp : 1 ≤ p) (hpn : p + (p + 1) ≤ n)
    (d : ℕ) (hd : d < p * (p + 1)) : ¬ Sep n d := by
  intro hsep
  obtain ⟨A, B, hA, hB, hnc, hsame⟩ := lower_bound_pair n p hp hpn
  obtain ⟨P, hPinv, hPdeg, hPne⟩ := hsep A B hA hB hnc
  exact hPne (hsame P hPinv.toSymm (by omega))

end WeightedGraphDegree
