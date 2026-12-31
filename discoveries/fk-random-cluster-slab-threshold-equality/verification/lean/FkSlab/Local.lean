import FkSlab.Defs

/-!
# Section 2: Sharp-threshold inequalities (`\eqref{bool}`, `\eqref{level}`) and Lemma `local`

This file proves:
1. Finite-hypercube Bonami–Beckner inequality (`L² → L⁴` at `ρ = 1/√3`) and dual `L^{4/3} → L²` bound
2. Talagrand's variance–influence inequality on the finite Boolean cube `{0,1}^N`
3. Sequential-sampling FK sharp-threshold inequality `\eqref{bool}` (via `M`-bit dyadic truncations)
4. Level-set average inequality `\eqref{level}`
5. Lattice estimates for Lemma `local` (free-box connection lower bound, `U(k,n)` integral/a.e. bounds,
   and power-law decay of `h_k(p) = φ_p(B_k ↮ ∞)`).
-/

namespace FkSlab

open scoped BigOperators
open Finset

/-! ## Part 1: Finite Boolean hypercube hypercontractivity and Talagrand's inequality -/

namespace Cube

/-- The `N`-dimensional Boolean cube `{false, true}^N`. -/
abbrev Space (N : ℕ) := Fin N → Bool

/-- Uniform expectation on `{false, true}^N`. -/
noncomputable def expect {N : ℕ} (f : Space N → ℝ) : ℝ :=
  (∑ x : Space N, f x) / (2 : ℝ) ^ N

/-- Update bit `i` of `x` to `b`. -/
def setBit {N : ℕ} (x : Space N) (i : Fin N) (b : Bool) : Space N :=
  Function.update x i b

/-- Walsh–Fourier character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}` (`true ↦ -1`, `false ↦ +1`). -/
def chi {N : ℕ} (S : Finset (Fin N)) (x : Space N) : ℝ :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else 1

/-- Fourier coefficient `f̂(S) = E[f · χ_S]`. -/
noncomputable def fourier {N : ℕ} (f : Space N → ℝ) (S : Finset (Fin N)) : ℝ :=
  expect (fun x => f x * chi S x)

/-- Bonami–Beckner noise operator `T_ρ f(x) = ∑_S ρ^{|S|} f̂(S) χ_S(x)`. -/
noncomputable def noiseOp {N : ℕ} (ρ : ℝ) (f : Space N → ℝ) (x : Space N) : ℝ :=
  ∑ S : Finset (Fin N), ρ ^ S.card * fourier f S * chi S x

/-- Discrete derivative `D_i f(x) = (f(x_{i↦false}) - f(x_{i↦true})) / 2`. -/
noncomputable def deriv {N : ℕ} (i : Fin N) (f : Space N → ℝ) (x : Space N) : ℝ :=
  (f (setBit x i false) - f (setBit x i true)) / 2

/-- Influence of bit `i` on a Boolean function `g : Space N → Bool`. -/
noncomputable def influence {N : ℕ} (i : Fin N) (g : Space N → Bool) : ℝ :=
  expect (fun x => if g (setBit x i false) ≠ g (setBit x i true) then 1 else 0)

lemma card_space (N : ℕ) : (Fintype.card (Space N) : ℝ) = (2 : ℝ) ^ N := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

lemma expect_const {N : ℕ} (c : ℝ) : expect (fun _ : Space N => c) = c := by
  unfold expect; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_space]
  field_simp

lemma expect_add {N : ℕ} (f g : Space N → ℝ) :
    expect (fun x => f x + g x) = expect f + expect g := by
  unfold expect; rw [Finset.sum_add_distrib, add_div]

lemma expect_sub {N : ℕ} (f g : Space N → ℝ) :
    expect (fun x => f x - g x) = expect f - expect g := by
  unfold expect; rw [Finset.sum_sub_distrib, sub_div]

lemma expect_const_mul {N : ℕ} (c : ℝ) (f : Space N → ℝ) :
    expect (fun x => c * f x) = c * expect f := by
  unfold expect; rw [← Finset.mul_sum, mul_div_assoc]

lemma expect_nonneg {N : ℕ} {f : Space N → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ expect f :=
  div_nonneg (Finset.sum_nonneg fun x _ => hf x) (by positivity)

lemma expect_mono {N : ℕ} {f g : Space N → ℝ} (h : ∀ x, f x ≤ g x) :
    expect f ≤ expect g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

lemma chi_sq {N : ℕ} (S : Finset (Fin N)) (x : Space N) : chi S x * chi S x = 1 := by
  unfold chi; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by cases x i <;> norm_num

lemma chi_mul {N : ℕ} (S T : Finset (Fin N)) (x : Space N) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  -- Split into `S ∩ T`, `S \ T`, `T \ S`.
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := by
    ext i; simp [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
  have h1 : (∏ i ∈ S, if x i then (-1 : ℝ) else 1) =
      (∏ i ∈ S \ T, if x i then (-1 : ℝ) else 1) * (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) := by
    have hd : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
    rw [← Finset.prod_union hd, Finset.sdiff_union_inter]
  have h2 : (∏ i ∈ T, if x i then (-1 : ℝ) else 1) =
      (∏ i ∈ T \ S, if x i then (-1 : ℝ) else 1) * (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) := by
    have hd : Disjoint (T \ S) (S ∩ T) := by
      rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S
    rw [← Finset.prod_union hd, Finset.inter_comm, Finset.sdiff_union_inter]
  have h3 : (∏ i ∈ symmDiff S T, if x i then (-1 : ℝ) else 1) =
      (∏ i ∈ S \ T, if x i then (-1 : ℝ) else 1) * (∏ i ∈ T \ S, if x i then (-1 : ℝ) else 1) := by
    have hd : Disjoint (S \ T) (T \ S) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [hsd, Finset.prod_union hd]
  rw [h1, h2, h3]
  have hsq : (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) *
      (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) = 1 := chi_sq (S ∩ T) x
  calc ((∏ i ∈ S \ T, if x i then (-1 : ℝ) else 1) * (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1)) *
        ((∏ i ∈ T \ S, if x i then (-1 : ℝ) else 1) * (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1))
      = (∏ i ∈ S \ T, if x i then (-1 : ℝ) else 1) * (∏ i ∈ T \ S, if x i then (-1 : ℝ) else 1) *
        ((∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) * (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1)) := by ring
    _ = _ := by rw [hsq, mul_one]

lemma expect_chi {N : ℕ} (S : Finset (Fin N)) :
    expect (chi S) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS; rw [if_pos rfl]; change expect (fun _ => (1 : ℝ)) = 1; exact expect_const 1
  · rw [if_neg hS]
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    obtain ⟨i, hi⟩ := hne
    -- Pair each `x` with `flip x i`!
    let flip (x : Space N) : Space N := Function.update x i (!x i)
    have hinv : ∀ x, flip (flip x) = x := fun x => by
      funext j; by_cases hj : j = i
      · subst hj; simp [flip]
      · simp [flip, Function.update_of_ne hj]
    have hneg : ∀ x, chi S (flip x) = -chi S x := fun x => by
      unfold chi
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
      have hrest : ∏ j ∈ S.erase i, (if flip x j then (-1 : ℝ) else 1) =
          ∏ j ∈ S.erase i, (if x j then (-1 : ℝ) else 1) :=
        Finset.prod_congr rfl fun j hj => by
          simp [flip, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest]; cases hx : x i <;> simp [flip, hx]
    have hsum : ∑ x : Space N, chi S x = -∑ x : Space N, chi S x := by
      let eqv := Equiv.ofBijective flip ⟨Function.LeftInverse.injective hinv,
        Function.RightInverse.surjective hinv⟩
      rw [← Equiv.sum_comp eqv]
      calc ∑ x : Space N, chi S (eqv x)
          = ∑ x : Space N, -chi S x := Finset.sum_congr rfl fun x _ => hneg x
        _ = -∑ x : Space N, chi S x := Finset.sum_neg_distrib (fun x => chi S x)
        _ = -∑ x : Space N, chi S (eqv x) := by rw [Equiv.sum_comp eqv]
    unfold expect
    have h0 : ∑ x : Space N, chi S x = 0 := by linarith
    rw [h0, zero_div]

lemma chi_orthog {N : ℕ} (S T : Finset (Fin N)) :
    expect (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  simp_rw [chi_mul, expect_chi]
  congr 1; apply propext
  exact symmDiff_eq_bot

lemma fourier_expansion {N : ℕ} (f : Space N → ℝ) (x : Space N) :
    f x = ∑ S : Finset (Fin N), fourier f S * chi S x := by
  -- Show both sides agree by `noiseOp 1` / orthogonality of `{χ_S}` on `Space N → ℝ`!
  -- Actually even simpler: directly expand `∑ S, chi S y * chi S x = 2^N * 1_{x = y}`!
  have hdelta : ∀ y : Space N, ∑ S : Finset (Fin N), chi S y * chi S x =
      if y = x then (2 : ℝ) ^ N else 0 := by
    intro y
    have hprod : ∑ S : Finset (Fin N), chi S y * chi S x =
        ∏ i : Fin N, (1 + (if y i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1)) := by
      have : ∀ S : Finset (Fin N), chi S y * chi S x =
          ∏ i ∈ S, ((if y i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1)) := fun S => by
        unfold chi; rw [← Finset.prod_mul_distrib]
      simp_rw [this]
      have hpa : ∏ i : Fin N, ((if y i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1) + 1) =
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
            (∏ i ∈ S, (if y i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1)) * ∏ i ∈ Finset.univ \ S, (1 : ℝ) :=
        Finset.prod_add _ _ _
      calc ∑ S : Finset (Fin N), ∏ i ∈ S, (if y i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1)
          = ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
              (∏ i ∈ S, (if y i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1)) * ∏ _i ∈ Finset.univ \ S, (1 : ℝ) := by
            rw [Finset.powerset_univ]; exact Finset.sum_congr rfl fun S _ => by rw [Finset.prod_const_one, mul_one]
        _ = ∏ i : Fin N, ((if y i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1) + 1) := hpa.symm
        _ = ∏ i : Fin N, (1 + (if y i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1)) :=
            Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hprod]
    by_cases hyx : y = x
    · subst hyx; rw [if_pos rfl]
      calc ∏ i : Fin N, (1 + (if y i then (-1 : ℝ) else 1) * (if y i then (-1 : ℝ) else 1))
          = ∏ _i : Fin N, (2 : ℝ) := Finset.prod_congr rfl fun i _ => by cases y i <;> norm_num
        _ = (2 : ℝ) ^ N := by simp
    · rw [if_neg hyx]
      have hex : ∃ i : Fin N, y i ≠ x i := by
        by_contra hall; push_neg at hall; exact hyx (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by
        cases hy : y i <;> cases hx : x i <;> simp_all)
  unfold fourier expect
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ y : Space N, ∑ S : Finset (Fin N), f y * chi S y * chi S x =
      f y * ∑ S : Finset (Fin N), chi S y * chi S x := fun y => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [this, hdelta]
  simp [ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]

lemma parseval {N : ℕ} (f g : Space N → ℝ) :
    expect (fun x => f x * g x) = ∑ S : Finset (Fin N), fourier f S * fourier g S := by
  have hL : expect (fun x => f x * g x) =
      expect (fun x => ∑ S : Finset (Fin N), fourier f S * (g x * chi S x)) := by
    congr 1; funext x; conv_lhs => rw [fourier_expansion f x]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hL]; unfold expect; rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]; rfl

lemma fourier_noiseOp {N : ℕ} (ρ : ℝ) (f : Space N → ℝ) (S : Finset (Fin N)) :
    fourier (noiseOp ρ f) S = ρ ^ S.card * fourier f S := by
  unfold fourier noiseOp
  have : expect (fun x => (∑ T : Finset (Fin N), ρ ^ T.card * fourier f T * chi T x) * chi S x) =
      ∑ T : Finset (Fin N), (ρ ^ T.card * fourier f T) * expect (fun x => chi T x * chi S x) := by
    unfold expect; simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => ?_
    calc (∑ x : Space N, ρ ^ T.card * fourier f T * chi T x * chi S x) / (2 : ℝ) ^ N
        = (ρ ^ T.card * fourier f T * ∑ x : Space N, chi T x * chi S x) / (2 : ℝ) ^ N := by
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ρ ^ T.card * fourier f T * ((∑ x : Space N, chi T x * chi S x) / (2 : ℝ) ^ N) := by
          rw [mul_div_assoc]
  rw [this]; simp_rw [chi_orthog]
  calc ∑ T : Finset (Fin N), ρ ^ T.card * fourier f T * (if T = S then 1 else 0)
      = ∑ T : Finset (Fin N), if T = S then ρ ^ S.card * fourier f S else 0 :=
        Finset.sum_congr rfl fun T _ => by by_cases h : T = S <;> simp [h]
    _ = ρ ^ S.card * fourier f S := by simp

lemma fourier_deriv {N : ℕ} (i : Fin N) (f : Space N → ℝ) (S : Finset (Fin N)) :
    fourier (deriv i f) S = if i ∈ S then 0 else fourier f (insert i S) := by
  -- Expand `f` in Fourier basis: `deriv i (chi T) = if i ∈ T then chi (T.erase i) else 0`!
  have hderiv_chi : ∀ (T : Finset (Fin N)) (x : Space N),
      deriv i (chi T) x = if i ∈ T then chi (T.erase i) x else 0 := fun T x => by
    unfold deriv chi
    by_cases hi : i ∈ T
    · rw [if_pos hi, ← Finset.mul_prod_erase T _ hi, ← Finset.mul_prod_erase T _ hi]
      have h1 : ∏ j ∈ T.erase i, (if setBit x i false j then (-1 : ℝ) else 1) =
          ∏ j ∈ T.erase i, (if x j then (-1 : ℝ) else 1) :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ i := Finset.ne_of_mem_erase hj
          simp only [setBit, Function.update_of_ne hne]
      have h2 : ∏ j ∈ T.erase i, (if setBit x i true j then (-1 : ℝ) else 1) =
          ∏ j ∈ T.erase i, (if x j then (-1 : ℝ) else 1) :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ i := Finset.ne_of_mem_erase hj
          simp only [setBit, Function.update_of_ne hne]
      rw [h1, h2]; simp only [setBit, Function.update_self, Bool.false_eq_true, ↓reduceIte]; ring
    · rw [if_neg hi]
      have h1 : ∏ j ∈ T, (if setBit x i false j then (-1 : ℝ) else 1) =
          ∏ j ∈ T, (if x j then (-1 : ℝ) else 1) :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ i := fun h => hi (h ▸ hj)
          simp only [setBit, Function.update_of_ne hne]
      have h2 : ∏ j ∈ T, (if setBit x i true j then (-1 : ℝ) else 1) =
          ∏ j ∈ T, (if x j then (-1 : ℝ) else 1) :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ i := fun h => hi (h ▸ hj)
          simp only [setBit, Function.update_of_ne hne]
      rw [h1, h2]; ring
  have hderiv_exp : ∀ x, deriv i f x =
      ∑ T : Finset (Fin N), fourier f T * (if i ∈ T then chi (T.erase i) x else 0) := fun x => by
    unfold deriv
    conv_lhs => rw [fourier_expansion f (setBit x i false), fourier_expansion f (setBit x i true)]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => ?_
    have := hderiv_chi T x; unfold deriv at this
    calc (fourier f T * chi T (setBit x i false) - fourier f T * chi T (setBit x i true)) / 2
        = fourier f T * ((chi T (setBit x i false) - chi T (setBit x i true)) / 2) := by ring
      _ = fourier f T * (if i ∈ T then chi (T.erase i) x else 0) := by rw [this]
  unfold fourier; simp_rw [hderiv_exp]
  have hswap : expect (fun x => (∑ T : Finset (Fin N), fourier f T * (if i ∈ T then chi (T.erase i) x else 0)) * chi S x) =
      ∑ T : Finset (Fin N), if i ∈ T then fourier f T * expect (fun x => chi (T.erase i) x * chi S x) else 0 := by
    unfold expect; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hi : i ∈ T
    · rw [if_pos hi]; simp only [if_pos hi]
      calc (∑ x : Space N, fourier f T * chi (T.erase i) x * chi S x) / (2 : ℝ) ^ N
          = (fourier f T * ∑ x : Space N, chi (T.erase i) x * chi S x) / (2 : ℝ) ^ N := by
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = fourier f T * ((∑ x : Space N, chi (T.erase i) x * chi S x) / (2 : ℝ) ^ N) := by
            rw [mul_div_assoc]
    · simp [hi]
  rw [hswap]; simp_rw [chi_orthog]
  by_cases hi : i ∈ S
  · rw [if_pos hi]; apply Finset.sum_eq_zero; intro T _
    split_ifs with h1 h2
    · exfalso; exact (Finset.notMem_erase i T) (h2.symm ▸ hi)
    · ring
    · rfl
  · rw [if_neg hi]
    calc ∑ T : Finset (Fin N), (if i ∈ T then fourier f T * (if T.erase i = S then 1 else 0) else 0)
        = ∑ T : Finset (Fin N), if T = insert i S then fourier f (insert i S) else 0 :=
          Finset.sum_congr rfl fun T _ => by
            by_cases hT : T = insert i S
            · subst hT; simp [Finset.mem_insert_self, Finset.erase_insert hi]
            · rw [if_neg hT]; split_ifs with h1 h2
              · exfalso; apply hT; rw [← h2, Finset.insert_erase h1]
              · ring
              · rfl
      _ = fourier f (insert i S) := by simp

/-- Bonami–Beckner `L² → L⁴` hypercontractive inequality at `ρ = 1/√3`. -/
theorem hypercontractive_two_four {N : ℕ} (f : Space N → ℝ) :
    expect (fun x => (noiseOp (1 / Real.sqrt 3) f x) ^ 4) ≤ (expect (fun x => (f x) ^ 2)) ^ 2 := by
  set ρ : ℝ := 1 / Real.sqrt 3
  have hρ2 : ρ ^ 2 = 1 / 3 := by dsimp [ρ]; rw [one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  induction N with
  | zero =>
    have hconst : ∀ g : Space 0 → ℝ, noiseOp ρ g = g := fun g => by
      funext x; unfold noiseOp
      have hsub : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Finset.eq_empty_of_isEmpty S
      rw [hsub, Finset.sum_singleton]
      simp only [Finset.card_empty, pow_zero, one_mul, chi, Finset.prod_empty, mul_one]
      have hx : ∀ y : Space 0, y = x := fun y => funext fun i => isEmptyElim i
      calc fourier g ∅ = expect (fun y => g y * 1) := by unfold fourier chi; simp
        _ = expect (fun _ => g x) := by congr 1; funext y; rw [hx y, mul_one]
        _ = g x := expect_const _
    rw [hconst f]
    have hx : ∀ x y : Space 0, x = y := fun x y => funext fun i => isEmptyElim i
    have hfx : f = fun _ => f (fun i => isEmptyElim i) := funext fun x => congrArg f (hx x _)
    rw [hfx, expect_const, expect_const]; apply le_of_eq; ring
  | succ N ih =>
    -- Split on the last coordinate `last : Fin (N + 1)`.
    let last : Fin (N + 1) := Fin.last N
    let mkX (b : Bool) (y : Space N) : Space (N + 1) := Fin.snoc y b
    let split : (Bool × Space N) ≃ Space (N + 1) :=
      { toFun := fun ⟨b, y⟩ => mkX b y
        invFun := fun x => (x last, Fin.init x)
        left_inv := fun ⟨b, y⟩ => by
          ext
          · simp [mkX, last, Fin.snoc_last]
          · simp [mkX, Fin.init_snoc]
        right_inv := fun x => Fin.snoc_init_self x }
    have hexp_split : ∀ g : Space (N + 1) → ℝ,
        expect g = (expect (fun y => g (mkX false y)) + expect (fun y => g (mkX true y))) / 2 := by
      intro g; unfold expect
      rw [← Equiv.sum_comp split, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [split, Equiv.coe_fn_mk, pow_succ]; ring
    let a (y : Space N) : ℝ := (f (mkX false y) + f (mkX true y)) / 2
    let b (y : Space N) : ℝ := (f (mkX false y) - f (mkX true y)) / 2
    have hT_split : ∀ y : Space N,
        noiseOp ρ f (mkX false y) = noiseOp ρ a y + ρ * noiseOp ρ b y ∧
        noiseOp ρ f (mkX true y) = noiseOp ρ a y - ρ * noiseOp ρ b y := by
      intro y
      -- Split sum over `S ⊆ Fin (N + 1)` into `last ∉ S` and `last ∈ S`.
      have hf_a : ∀ S : Finset (Fin N), fourier a S = fourier f (S.image Fin.castSucc) := fun S => by
        rw [show fourier a S = expect (fun z => a z * chi S z) from rfl]
        rw [show fourier f (S.image Fin.castSucc) = expect (fun x => f x * chi (S.image Fin.castSucc) x) from rfl]
        rw [hexp_split]
        have hchi_cs : ∀ bv z, chi (S.image Fin.castSucc) (mkX bv z) = chi S z := fun bv z => by
          unfold chi; rw [Finset.prod_image (fun i _ j _ h => Fin.castSucc_inj.mp h)]
          exact Finset.prod_congr rfl fun i _ => by simp [mkX, Fin.snoc_castSucc]
        simp_rw [hchi_cs]; rw [← expect_add]; unfold expect
        have hadd : ∑ z : Space N, (f (mkX false z) * chi S z + f (mkX true z) * chi S z) =
            2 * ∑ z : Space N, a z * chi S z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by dsimp [a]; ring
        rw [hadd]; ring
      have hf_b : ∀ S : Finset (Fin N), fourier b S = fourier f (insert last (S.image Fin.castSucc)) := fun S => by
        rw [show fourier b S = expect (fun z => b z * chi S z) from rfl]
        rw [show fourier f (insert last (S.image Fin.castSucc)) =
          expect (fun x => f x * chi (insert last (S.image Fin.castSucc)) x) from rfl]
        rw [hexp_split]
        have hnm : last ∉ S.image Fin.castSucc := fun h => by
          rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
          exact (Fin.castSucc_lt_last i).ne hi
        have hchi_ins : ∀ bv z, chi (insert last (S.image Fin.castSucc)) (mkX bv z) =
            (if bv then (-1 : ℝ) else 1) * chi S z := fun bv z => by
          unfold chi; rw [Finset.prod_insert hnm, Finset.prod_image (fun i _ j _ h => Fin.castSucc_inj.mp h)]
          congr 1; · simp [mkX, last, Fin.snoc_last]
          · exact Finset.prod_congr rfl fun i _ => by simp [mkX, Fin.snoc_castSucc]
        have hstep : ∀ z : Space N,
            f (mkX false z) * chi (insert last (S.image Fin.castSucc)) (mkX false z) +
            f (mkX true z) * chi (insert last (S.image Fin.castSucc)) (mkX true z) =
            2 * (b z * chi S z) := fun z => by
          rw [hchi_ins false z, hchi_ins true z]; dsimp [b]; simp; ring
        rw [← expect_add]; unfold expect
        have hsum_eq : ∑ z : Space N, (f (mkX false z) * chi (insert last (S.image Fin.castSucc)) (mkX false z) +
              f (mkX true z) * chi (insert last (S.image Fin.castSucc)) (mkX true z)) =
            2 * ∑ z : Space N, b z * chi S z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => hstep z
        rw [hsum_eq]; ring
      have hsplit_sum : ∀ bv : Bool,
          noiseOp ρ f (mkX bv y) =
          noiseOp ρ a y + (if bv then (-1 : ℝ) else 1) * (ρ * noiseOp ρ b y) := fun bv => by
        unfold noiseOp
        have hpart : (Finset.univ : Finset (Finset (Fin (N + 1)))) =
            (Finset.univ.image (fun S : Finset (Fin N) => S.image Fin.castSucc)) ∪
            (Finset.univ.image (fun S : Finset (Fin N) => insert last (S.image Fin.castSucc))) := by
          ext T; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
          let S : Finset (Fin N) := Finset.univ.filter (fun i => i.castSucc ∈ T)
          have hsub : S.image Fin.castSucc = T.erase last := by
            ext j; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact ⟨(Fin.castSucc_lt_last i).ne, hi⟩
            · rintro ⟨hne, hj⟩; exact ⟨j.castPred hne, by simpa [Fin.castSucc_castPred] using hj, Fin.castSucc_castPred j hne⟩
          by_cases hl : last ∈ T
          · exact Or.inr ⟨S, by rw [hsub, Finset.insert_erase hl]⟩
          · exact Or.inl ⟨S, by rw [hsub, Finset.erase_eq_of_notMem hl]⟩
        have hdisj : Disjoint (Finset.univ.image (fun S : Finset (Fin N) => S.image Fin.castSucc))
            (Finset.univ.image (fun S : Finset (Fin N) => insert last (S.image Fin.castSucc))) :=
          Finset.disjoint_left.mpr fun T h1 h2 => by
            rcases Finset.mem_image.mp h1 with ⟨S1, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨S2, _, heq⟩
            have hmem : last ∈ S1.image Fin.castSucc := heq ▸ Finset.mem_insert_self last _
            rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
            exact (Fin.castSucc_lt_last i).ne hi
        have hinj1 : Function.Injective (fun S : Finset (Fin N) => S.image Fin.castSucc) := fun S1 S2 h => by
          ext i; have hi : i.castSucc ∈ S1.image Fin.castSucc ↔ i.castSucc ∈ S2.image Fin.castSucc :=
            iff_of_eq (congrArg (fun T => i.castSucc ∈ T) h)
          simpa [Fin.castSucc_inj] using hi
        have hinj2 : Function.Injective (fun S : Finset (Fin N) => insert last (S.image Fin.castSucc)) := fun S1 S2 h => by
          ext i
          have hmem : i.castSucc ∈ insert last (S1.image Fin.castSucc) ↔ i.castSucc ∈ insert last (S2.image Fin.castSucc) :=
            iff_of_eq (congrArg (fun T => i.castSucc ∈ T) h)
          have hne : i.castSucc ≠ last := (Fin.castSucc_lt_last i).ne
          simp only [Finset.mem_insert, Finset.mem_image, Fin.castSucc_inj, hne,
                     false_or, exists_eq_right] at hmem
          exact hmem
        rw [hpart, Finset.sum_union hdisj,
            Finset.sum_image (fun _ _ _ _ h => hinj1 h),
            Finset.sum_image (fun _ _ _ _ h => hinj2 h)]
        congr 1
        · refine Finset.sum_congr rfl fun S _ => ?_
          have hcard : (S.image Fin.castSucc).card = S.card :=
            Finset.card_image_of_injective S (fun _ _ h => Fin.castSucc_inj.mp h)
          have hchi : chi (S.image Fin.castSucc) (mkX bv y) = chi S y := by
            unfold chi; rw [Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
            exact Finset.prod_congr rfl fun i _ => by simp [mkX, Fin.snoc_castSucc]
          rw [hcard, hchi, hf_a S]
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          have hnm : last ∉ S.image Fin.castSucc := fun h => by
            rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact (Fin.castSucc_lt_last i).ne hi
          have hcard : (insert last (S.image Fin.castSucc)).card = S.card + 1 := by
            rw [Finset.card_insert_of_notMem hnm, Finset.card_image_of_injective S (fun _ _ h => Fin.castSucc_inj.mp h)]
          have hchi : chi (insert last (S.image Fin.castSucc)) (mkX bv y) = (if bv then (-1 : ℝ) else 1) * chi S y := by
            unfold chi; rw [Finset.prod_insert hnm, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
            congr 1; · simp [mkX, last, Fin.snoc_last]
            · exact Finset.prod_congr rfl fun i _ => by simp [mkX, Fin.snoc_castSucc]
          rw [hcard, pow_succ, hchi, hf_b S]; ring
      exact ⟨by simpa using hsplit_sum false, by simpa [sub_eq_add_neg] using hsplit_sum true⟩
    rw [hexp_split]
    have havg : (expect (fun y => (noiseOp ρ f (mkX false y)) ^ 4) +
        expect (fun y => (noiseOp ρ f (mkX true y)) ^ 4)) / 2 =
        expect (fun y => (noiseOp ρ a y) ^ 4 + 2 * (noiseOp ρ a y) ^ 2 * (noiseOp ρ b y) ^ 2 +
          (1 / 9) * (noiseOp ρ b y) ^ 4) := by
      rw [← expect_add]; unfold expect
      calc (∑ y : Space N, ((noiseOp ρ f (mkX false y)) ^ 4 + (noiseOp ρ f (mkX true y)) ^ 4)) / (2 : ℝ) ^ N / 2
          = (∑ y : Space N, 2 * ((noiseOp ρ a y) ^ 4 + 2 * (noiseOp ρ a y) ^ 2 * (noiseOp ρ b y) ^ 2 +
              (1 / 9) * (noiseOp ρ b y) ^ 4)) / (2 : ℝ) ^ N / 2 := by
            congr 2; refine Finset.sum_congr rfl fun y _ => ?_
            rw [(hT_split y).1, (hT_split y).2]
            have hρ4 : ρ ^ 4 = 1 / 9 := by rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, hρ2]; norm_num
            have hexp : ∀ u v : ℝ, (u + ρ * v) ^ 4 + (u - ρ * v) ^ 4 =
                2 * (u ^ 4 + 6 * ρ ^ 2 * u ^ 2 * v ^ 2 + ρ ^ 4 * v ^ 4) := fun _ _ => by ring
            rw [hexp, hρ2, hρ4]; ring
        _ = (∑ y : Space N, ((noiseOp ρ a y) ^ 4 + 2 * (noiseOp ρ a y) ^ 2 * (noiseOp ρ b y) ^ 2 +
              (1 / 9) * (noiseOp ρ b y) ^ 4)) / (2 : ℝ) ^ N := by rw [← Finset.mul_sum]; ring
    rw [havg]
    set A := noiseOp ρ a
    set B := noiseOp ρ b
    -- Cauchy-Schwarz: E[A^2 B^2] ≤ √(E[A^4]) √(E[B^4])
    have hcs : (expect (fun y => A y ^ 2 * B y ^ 2)) ^ 2 ≤
        expect (fun y => A y ^ 4) * expect (fun y => B y ^ 4) := by
      unfold expect
      have hfin := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y : Space N => A y ^ 2) (fun y => B y ^ 2)
      have h1 : (∑ y : Space N, A y ^ 2 * B y ^ 2) ^ 2 ≤
          (∑ y : Space N, A y ^ 4) * (∑ y : Space N, B y ^ 4) := by
        convert hfin using 2
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · exact Finset.sum_congr rfl fun _ _ => by ring
      rw [div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have hA4_nn : 0 ≤ expect (fun y => A y ^ 4) := expect_nonneg fun _ => by positivity
    have hB4_nn : 0 ≤ expect (fun y => B y ^ 4) := expect_nonneg fun _ => by positivity
    have h2ab : expect (fun y => A y ^ 2 * B y ^ 2) ≤ expect (fun y => (a y) ^ 2) * expect (fun y => (b y) ^ 2) := by
      have ha4 := ih a; have hb4 := ih b
      have hsq : (expect (fun y => A y ^ 2 * B y ^ 2)) ^ 2 ≤
          (expect (fun y => (a y) ^ 2) * expect (fun y => (b y) ^ 2)) ^ 2 := by
        calc (expect (fun y => A y ^ 2 * B y ^ 2)) ^ 2
            ≤ expect (fun y => A y ^ 4) * expect (fun y => B y ^ 4) := hcs
          _ ≤ (expect (fun y => (a y) ^ 2)) ^ 2 * (expect (fun y => (b y) ^ 2)) ^ 2 :=
              mul_le_mul ha4 hb4 hB4_nn (by positivity)
          _ = (expect (fun y => (a y) ^ 2) * expect (fun y => (b y) ^ 2)) ^ 2 := by ring
      nlinarith [expect_nonneg (f := fun y => A y ^ 2 * B y ^ 2) (fun _ => by positivity),
                 mul_nonneg (expect_nonneg (f := fun y => (a y) ^ 2) (fun _ => by positivity))
                            (expect_nonneg (f := fun y => (b y) ^ 2) (fun _ => by positivity))]
    have hL2_split : expect (fun x => (f x) ^ 2) = expect (fun y => (a y) ^ 2) + expect (fun y => (b y) ^ 2) := by
      rw [hexp_split, ← expect_add, ← expect_add]; unfold expect
      calc (∑ y : Space N, ((f (mkX false y)) ^ 2 + (f (mkX true y)) ^ 2)) / (2 : ℝ) ^ N / 2
          = (∑ y : Space N, 2 * ((a y) ^ 2 + (b y) ^ 2)) / (2 : ℝ) ^ N / 2 := by
            congr 2; exact Finset.sum_congr rfl fun y _ => by dsimp [a, b]; ring
        _ = (∑ y : Space N, ((a y) ^ 2 + (b y) ^ 2)) / (2 : ℝ) ^ N := by rw [← Finset.mul_sum]; ring
    rw [hL2_split,
        show expect (fun y => A y ^ 4 + 2 * A y ^ 2 * B y ^ 2 + 1 / 9 * B y ^ 4) =
          expect (fun y => A y ^ 4) + 2 * expect (fun y => A y ^ 2 * B y ^ 2) + (1 / 9) * expect (fun y => B y ^ 4) by
          rw [expect_add, expect_add]
          congr 1
          · congr 1; rw [← expect_const_mul]; congr 1; funext y; ring
          · rw [← expect_const_mul]]
    have ha4 := ih a; have hb4 := ih b
    nlinarith

/-- Dual Bonami–Beckner `L^{4/3} → L²` inequality at `ρ = 1/√3`. -/
theorem hypercontractive_fourthirds_two {N : ℕ} (u : Space N → ℝ) :
    expect (fun x => (noiseOp (1 / Real.sqrt 3) u x) ^ 2) ≤
      (expect (fun x => |u x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 2) := by
  set ρ : ℝ := 1 / Real.sqrt 3
  set v := noiseOp ρ u
  have hv_sq : expect (fun x => (v x) ^ 2) = expect (fun x => u x * noiseOp ρ v x) := by
    rw [show expect (fun x => (v x) ^ 2) = expect (fun x => v x * v x) by congr 1; funext x; ring]
    rw [parseval v v, parseval u (noiseOp ρ v)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [show fourier v S = ρ ^ S.card * fourier u S from fourier_noiseOp ρ u S,
        show fourier (noiseOp ρ v) S = ρ ^ S.card * (ρ ^ S.card * fourier u S) by
          rw [fourier_noiseOp, show fourier v S = ρ ^ S.card * fourier u S from fourier_noiseOp ρ u S]]
    ring
  have hholder : expect (fun x => u x * noiseOp ρ v x) ≤
      (expect (fun x => |u x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) *
      (expect (fun x => (noiseOp ρ v x) ^ 4)) ^ ((1 : ℝ) / 4) := by
    unfold expect
    have hconj : Real.HolderConjugate ((4 : ℝ) / 3) 4 := by
      constructor <;> norm_num
    have hfin := Real.inner_le_Lp_mul_Lq Finset.univ (fun x => |u x|) (fun x => |noiseOp ρ v x|) hconj
    have hle1 : ∑ x : Space N, u x * noiseOp ρ v x ≤ ∑ x : Space N, |u x| * |noiseOp ρ v x| :=
      Finset.sum_le_sum fun x _ => (le_abs_self _).trans_eq (abs_mul _ _)
    have h4 : ∀ x : Space N, |noiseOp ρ v x| ^ (4 : ℝ) = (noiseOp ρ v x) ^ 4 := fun x => by
      have heq : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      rw [heq, Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hsum_le : ∑ x : Space N, u x * noiseOp ρ v x ≤
        (∑ x : Space N, |u x| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) *
        (∑ x : Space N, (noiseOp ρ v x) ^ 4) ^ ((1 : ℝ) / 4) := by
      have h1 : (1 : ℝ) / ((4 : ℝ) / 3) = 3 / 4 := by norm_num
      have hsum4 : ∑ x : Space N, |noiseOp ρ v x| ^ (4 : ℝ) = ∑ x : Space N, (noiseOp ρ v x) ^ 4 :=
        Finset.sum_congr rfl fun x _ => h4 x
      have hfin_eq : ∑ x : Space N, |u x| * |noiseOp ρ v x| ≤
          (∑ x : Space N, |u x| ^ ((4 : ℝ) / 3)) ^ (1 / ((4 : ℝ) / 3)) *
          (∑ x : Space N, |noiseOp ρ v x| ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
        simpa only [Real.norm_eq_abs, abs_abs] using hfin
      rw [h1, hsum4] at hfin_eq
      exact hle1.trans hfin_eq
    have hsum_nn_u : 0 ≤ ∑ x : Space N, |u x| ^ ((4 : ℝ) / 3) :=
      Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _
    have hsum_nn_v : 0 ≤ ∑ x : Space N, (noiseOp ρ v x) ^ 4 :=
      Finset.sum_nonneg fun x _ => by positivity
    have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos (by norm_num) N
    calc (∑ x : Space N, u x * noiseOp ρ v x) / (2 : ℝ) ^ N
        ≤ ((∑ x : Space N, |u x| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) *
           (∑ x : Space N, (noiseOp ρ v x) ^ 4) ^ ((1 : ℝ) / 4)) / (2 : ℝ) ^ N :=
          div_le_div_of_nonneg_right hsum_le h2N_pos.le
      _ = ((∑ x : Space N, |u x| ^ ((4 : ℝ) / 3)) / (2 : ℝ) ^ N) ^ ((3 : ℝ) / 4) *
          ((∑ x : Space N, (noiseOp ρ v x) ^ 4) / (2 : ℝ) ^ N) ^ ((1 : ℝ) / 4) := by
          rw [Real.div_rpow hsum_nn_u h2N_pos.le, Real.div_rpow hsum_nn_v h2N_pos.le,
              div_mul_div_comm, ← Real.rpow_add h2N_pos]
          norm_num
  have hbb := hypercontractive_two_four v
  have hv4_nn : 0 ≤ expect (fun x => (noiseOp ρ v x) ^ 4) := expect_nonneg fun _ => by positivity
  have hv2_nn : 0 ≤ expect (fun x => (v x) ^ 2) := expect_nonneg fun _ => sq_nonneg _
  have hbb_r : (expect (fun x => (noiseOp ρ v x) ^ 4)) ^ ((1 : ℝ) / 4) ≤
      (expect (fun x => (v x) ^ 2)) ^ ((1 : ℝ) / 2) := by
    calc (expect (fun x => (noiseOp ρ v x) ^ 4)) ^ ((1 : ℝ) / 4)
        ≤ ((expect (fun x => (v x) ^ 2)) ^ (2 : ℕ)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow hv4_nn hbb (by norm_num)
      _ = ((expect (fun x => (v x) ^ 2)) ^ ((2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [Real.rpow_natCast]
      _ = (expect (fun x => (v x) ^ 2)) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_mul hv2_nn]
          congr 1; norm_num
  have hEu_nn : 0 ≤ expect (fun x => |u x| ^ ((4 : ℝ) / 3)) :=
    expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hcomb : expect (fun x => (v x) ^ 2) ≤
      (expect (fun x => |u x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) *
      (expect (fun x => (v x) ^ 2)) ^ ((1 : ℝ) / 2) :=
    (hv_sq.le.trans hholder).trans (mul_le_mul_of_nonneg_left hbb_r (Real.rpow_nonneg hEu_nn ((3 : ℝ) / 4)))
  set E2 := expect (fun x => (v x) ^ 2)
  set Eu := expect (fun x => |u x| ^ ((4 : ℝ) / 3))
  have hE2_nn : 0 ≤ E2 := hv2_nn
  by_cases h0 : E2 = 0
  · rw [h0]; exact Real.rpow_nonneg hEu_nn _
  · have hpos : 0 < E2 := lt_of_le_of_ne hE2_nn (Ne.symm h0)
    have hsqrt_le : E2 ^ ((1 : ℝ) / 2) ≤ Eu ^ ((3 : ℝ) / 4) := by
      have heq : E2 = E2 ^ ((1 : ℝ) / 2) * E2 ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hpos]; norm_num
      have hcomb' : E2 ^ ((1 : ℝ) / 2) * E2 ^ ((1 : ℝ) / 2) ≤ Eu ^ ((3 : ℝ) / 4) * E2 ^ ((1 : ℝ) / 2) := by
        rwa [← heq]
      exact le_of_mul_le_mul_right hcomb' (Real.rpow_pos_of_pos hpos ((1 : ℝ) / 2))
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hE2_nn ((1 : ℝ) / 2)) hsqrt_le 2
    calc E2 = (E2 ^ ((1 : ℝ) / 2)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hE2_nn]; norm_num
      _ ≤ (Eu ^ ((3 : ℝ) / 4)) ^ 2 := hsq
      _ = Eu ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hEu_nn]; norm_num

/-- Talagrand's variance–influence inequality on the finite Boolean cube `{false, true}^N`:
for any `g : Space N → Bool`, with `I = ∑_i I_i` and `ℓ = max_i I_i`, if `0 < ℓ < 1`:
`Var(g) ≤ (I / 4) * (ℓ^{1/4} + 4 log 3 / log(1 / ℓ))`. -/
theorem talagrand_cube {N : ℕ} (g : Space N → Bool) {ℓ : ℝ}
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < 1)
    (hℓ_ge : ∀ i : Fin N, influence i g ≤ ℓ) :
    let f : Space N → ℝ := fun x => if g x then 1 else 0
    let I : ℝ := ∑ i : Fin N, influence i g
    expect (fun x => (f x) ^ 2) - (expect f) ^ 2 ≤
      (I / 4) * (ℓ ^ ((1 : ℝ) / 4) + 4 * Real.log 3 / Real.log (1 / ℓ)) := by
  dsimp only
  set f : Space N → ℝ := fun x => if g x then 1 else 0
  set I : ℝ := ∑ i : Fin N, influence i g
  -- Variance = ∑_{S ≠ ∅} f̂(S)^2
  have hvar : expect (fun x => (f x) ^ 2) - (expect f) ^ 2 =
      ∑ S ∈ Finset.univ.erase ∅, (fourier f S) ^ 2 := by
    have hp := parseval f f
    have hsq : (fun x => f x * f x) = (fun x => (f x) ^ 2) := funext fun _ => by ring
    rw [hsq] at hp
    have h0 : fourier f ∅ = expect f := by unfold fourier chi; simp
    have hsame : ∑ S : Finset (Fin N), fourier f S * fourier f S =
        ∑ S : Finset (Fin N), (fourier f S) ^ 2 := Finset.sum_congr rfl fun _ _ => by ring
    rw [hp, hsame, ← Finset.add_sum_erase Finset.univ (fun S => (fourier f S) ^ 2) (Finset.mem_univ ∅), h0]
    ring
  -- Total influence identity: ∑_S |S| f̂(S)^2 = I / 4.
  have hDi_sq : ∀ i : Fin N, expect (fun x => (deriv i f x) ^ 2) = influence i g / 4 := fun i => by
    unfold deriv influence; unfold expect; rw [div_div]
    calc (∑ x : Space N, ((f (setBit x i false) - f (setBit x i true)) / 2) ^ 2) / (2 : ℝ) ^ N
        = (∑ x : Space N, (if g (setBit x i false) ≠ g (setBit x i true) then (1 : ℝ) else 0) / 4) / (2 : ℝ) ^ N := by
          congr 1; refine Finset.sum_congr rfl fun x _ => ?_
          dsimp [f]; cases g (setBit x i false) <;> cases g (setBit x i true) <;> norm_num
      _ = (∑ x : Space N, if g (setBit x i false) ≠ g (setBit x i true) then (1 : ℝ) else 0) / ((2 : ℝ) ^ N * 4) := by
          rw [← Finset.sum_div]; ring
  have hlevel_sum : ∑ S : Finset (Fin N), (S.card : ℝ) * (fourier f S) ^ 2 = I / 4 := by
    have h1 : ∀ i : Fin N, ∑ S : Finset (Fin N), (if i ∈ S then (fourier f S) ^ 2 else 0) = influence i g / 4 := by
      intro i; rw [← hDi_sq i]
      have hp := parseval (deriv i f) (deriv i f)
      rw [show (fun x => deriv i f x * deriv i f x) = (fun x => (deriv i f x) ^ 2) from funext fun _ => by ring] at hp
      rw [hp]; simp_rw [fourier_deriv]
      have hterm : ∀ S : Finset (Fin N),
          (if i ∈ S then 0 else fourier f (insert i S)) * (if i ∈ S then 0 else fourier f (insert i S)) =
          if i ∉ S then (fourier f (insert i S)) ^ 2 else 0 := fun S => by
        by_cases hi : i ∈ S <;> simp [hi, sq]
      simp_rw [hterm, ← Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun S _ => insert i S)
      · intro S _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i S⟩
      · intro S1 h1 S2 h2 heq
        have hn1 : i ∉ S1 := (Finset.mem_filter.mp h1).2
        have hn2 : i ∉ S2 := (Finset.mem_filter.mp h2).2
        have := congrArg (fun T => T.erase i) heq
        rwa [Finset.erase_insert hn1, Finset.erase_insert hn2] at this
      · intro T hT
        exact ⟨T.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i T⟩,
          Finset.insert_erase (Finset.mem_filter.mp hT).2⟩
      · intro _ _; rfl
    calc ∑ S : Finset (Fin N), (S.card : ℝ) * (fourier f S) ^ 2
        = ∑ S : Finset (Fin N), ∑ i : Fin N, (if i ∈ S then (fourier f S) ^ 2 else 0) :=
          Finset.sum_congr rfl fun S _ => by simp [Finset.sum_ite, Finset.filter_mem_eq_inter]
      _ = ∑ i : Fin N, ∑ S : Finset (Fin N), (if i ∈ S then (fourier f S) ^ 2 else 0) := Finset.sum_comm
      _ = ∑ i : Fin N, influence i g / 4 := Finset.sum_congr rfl fun i _ => h1 i
      _ = I / 4 := by rw [← Finset.sum_div]
  -- Hypercontractive weighted sum: ∑_S |S| 3^{-|S|} f̂(S)^2 ≤ √ℓ * I / 4!
  have hDi_43 : ∀ i : Fin N,
      (expect (fun x => |deriv i f x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 2) ≤
      Real.sqrt ℓ * (influence i g / 4) := fun i => by
    have hval : expect (fun x => |deriv i f x| ^ ((4 : ℝ) / 3)) =
        ((1 / 2 : ℝ) ^ ((4 : ℝ) / 3)) * influence i g := by
      unfold deriv influence expect
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      change |(f (setBit x i false) - f (setBit x i true)) / 2| ^ ((4 : ℝ) / 3) = _
      dsimp only [f]; cases g (setBit x i false) <;> cases g (setBit x i true) <;>
        simp [Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0)] <;> norm_num
    have hI_nn : 0 ≤ influence i g := expect_nonneg fun _ => by split_ifs <;> norm_num
    rw [hval, Real.mul_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _) hI_nn]
    have hc : ((1 / 2 : ℝ) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = 1 / 4 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    rw [hc]
    have hI_r : (influence i g) ^ ((3 : ℝ) / 2) = Real.sqrt (influence i g) * influence i g := by
      have : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
      rw [this, Real.rpow_add_one' hI_nn (by norm_num), Real.sqrt_eq_rpow]
    rw [hI_r]
    have hsq_le : Real.sqrt (influence i g) ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt (hℓ_ge i)
    nlinarith
  have hweighted_sum : ∑ S : Finset (Fin N), (S.card : ℝ) * (3 : ℝ) ^ (-(S.card : ℤ)) * (fourier f S) ^ 2 ≤
      Real.sqrt ℓ * (I / 4) := by
    have h1 : ∀ i : Fin N, ∑ S : Finset (Fin N), (if i ∈ S then (3 : ℝ) ^ (-(S.card : ℤ)) * (fourier f S) ^ 2 else 0) ≤
        Real.sqrt ℓ * (influence i g / 4) := fun i => by
      have hhc := (hypercontractive_fourthirds_two (deriv i f)).trans (hDi_43 i)
      have hL : expect (fun x => (noiseOp (1 / Real.sqrt 3) (deriv i f) x) ^ 2) =
          ∑ S : Finset (Fin N), (if i ∈ S then (3 : ℝ) ^ (1 - (S.card : ℤ)) * (fourier f S) ^ 2 else 0) := by
        have hp := parseval (noiseOp (1 / Real.sqrt 3) (deriv i f)) (noiseOp (1 / Real.sqrt 3) (deriv i f))
        rw [show (fun x => noiseOp (1 / Real.sqrt 3) (deriv i f) x * noiseOp (1 / Real.sqrt 3) (deriv i f) x) =
          (fun x => (noiseOp (1 / Real.sqrt 3) (deriv i f) x) ^ 2) from funext fun _ => by ring] at hp
        rw [hp]; simp_rw [fourier_noiseOp, fourier_deriv]
        have hterm : ∀ S : Finset (Fin N),
            ((1 / Real.sqrt 3) ^ S.card * if i ∈ S then 0 else fourier f (insert i S)) *
            ((1 / Real.sqrt 3) ^ S.card * if i ∈ S then 0 else fourier f (insert i S)) =
            if i ∉ S then (3 : ℝ) ^ (-(S.card : ℤ)) * (fourier f (insert i S)) ^ 2 else 0 := fun S => by
          by_cases hi : i ∈ S
          · simp [hi]
          · simp only [hi, not_false_eq_true, ↓reduceIte]
            have hpow : (1 / Real.sqrt 3) ^ S.card * (1 / Real.sqrt 3) ^ S.card = (3 : ℝ) ^ (-(S.card : ℤ)) := by
              rw [← mul_pow, show (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = (3 : ℝ)⁻¹ by
                field_simp; rw [Real.sq_sqrt (by norm_num)], inv_pow, zpow_neg, zpow_natCast]
            calc ((1 / Real.sqrt 3) ^ S.card * fourier f (insert i S)) *
                  ((1 / Real.sqrt 3) ^ S.card * fourier f (insert i S))
                = ((1 / Real.sqrt 3) ^ S.card * (1 / Real.sqrt 3) ^ S.card) * (fourier f (insert i S)) ^ 2 := by ring
              _ = _ := by rw [hpow]
        simp_rw [hterm, ← Finset.sum_filter]
        apply Finset.sum_bij (fun S _ => insert i S)
        · intro S _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i S⟩
        · intro S1 h1 S2 h2 heq
          have := congrArg (fun T => T.erase i) heq
          rwa [Finset.erase_insert (Finset.mem_filter.mp h1).2,
               Finset.erase_insert (Finset.mem_filter.mp h2).2] at this
        · intro T hT
          exact ⟨T.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i T⟩,
            Finset.insert_erase (Finset.mem_filter.mp hT).2⟩
        · intro S hS
          have hcard : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem (Finset.mem_filter.mp hS).2
          rw [hcard]; congr 2; push_cast; ring
      rw [hL] at hhc
      refine le_trans ?_ hhc
      refine Finset.sum_le_sum fun S _ => ?_
      split_ifs
      · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)
      · exact le_rfl
    calc ∑ S : Finset (Fin N), (S.card : ℝ) * (3 : ℝ) ^ (-(S.card : ℤ)) * (fourier f S) ^ 2
        = ∑ S : Finset (Fin N), ∑ i : Fin N, (if i ∈ S then (3 : ℝ) ^ (-(S.card : ℤ)) * (fourier f S) ^ 2 else 0) :=
          Finset.sum_congr rfl fun S _ => by simp [Finset.sum_ite, Finset.filter_mem_eq_inter]; ring
      _ = ∑ i : Fin N, ∑ S : Finset (Fin N), (if i ∈ S then (3 : ℝ) ^ (-(S.card : ℤ)) * (fourier f S) ^ 2 else 0) :=
          Finset.sum_comm
      _ ≤ ∑ i : Fin N, Real.sqrt ℓ * (influence i g / 4) := Finset.sum_le_sum fun i _ => h1 i
      _ = Real.sqrt ℓ * (I / 4) := by rw [← Finset.mul_sum, ← Finset.sum_div]
  -- Split spectrum at `K = ⌊log(1 / ℓ) / (4 log 3)⌋`.
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogℓ_pos : 0 < Real.log (1 / ℓ) := Real.log_pos (by rw [one_lt_div hℓ_pos]; exact hℓ_lt)
  set K : ℕ := Nat.floor (Real.log (1 / ℓ) / (4 * Real.log 3))
  have hK_le : (K : ℝ) ≤ Real.log (1 / ℓ) / (4 * Real.log 3) := Nat.floor_le (by positivity)
  have hK_gt : Real.log (1 / ℓ) / (4 * Real.log 3) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  let low := (Finset.univ.erase ∅).filter (fun S : Finset (Fin N) => S.card ≤ K)
  let high := (Finset.univ.erase ∅).filter (fun S : Finset (Fin N) => K < S.card)
  have hpart : Finset.univ.erase (∅ : Finset (Fin N)) = low ∪ high := by
    ext S; simp only [low, high, Finset.mem_union, Finset.mem_filter]; constructor
    · intro h; by_cases hc : S.card ≤ K
      · exact Or.inl ⟨h, hc⟩
      · exact Or.inr ⟨h, not_le.mp hc⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint low high := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => not_lt_of_ge h1 h2)
  rw [hvar, hpart, Finset.sum_union hdisj]
  have hlow_bd : ∑ S ∈ low, (fourier f S) ^ 2 ≤ (I / 4) * ℓ ^ ((1 : ℝ) / 4) := by
    have h3K : ℓ ^ ((1 : ℝ) / 4) ≤ (3 : ℝ) ^ (-(K : ℤ)) := by
      have hlog_le : (K : ℝ) * Real.log 3 ≤ (1 / 4 : ℝ) * Real.log (1 / ℓ) := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log 3)).mp hK_le; linarith
      rw [← Real.exp_log (Real.rpow_pos_of_pos hℓ_pos _), Real.log_rpow hℓ_pos,
          zpow_neg, zpow_natCast, ← Real.exp_log (inv_pos.mpr (by positivity : (0 : ℝ) < (3 : ℝ) ^ K))]
      apply Real.exp_le_exp.mpr
      rw [Real.log_inv, Real.log_pow]
      have h1l : Real.log (1 / ℓ) = -Real.log ℓ := by rw [one_div, Real.log_inv]
      linarith
    have hmul : ℓ ^ ((1 : ℝ) / 4) * ∑ S ∈ low, (fourier f S) ^ 2 ≤ Real.sqrt ℓ * (I / 4) := by
      rw [Finset.mul_sum]
      calc ∑ S ∈ low, ℓ ^ ((1 : ℝ) / 4) * (fourier f S) ^ 2
          ≤ ∑ S ∈ low, (S.card : ℝ) * (3 : ℝ) ^ (-(S.card : ℤ)) * (fourier f S) ^ 2 :=
            Finset.sum_le_sum fun S hS => by
              have hne : S ≠ ∅ := Finset.ne_of_mem_erase (Finset.mem_filter.mp hS).1
              have h1S : (1 : ℝ) ≤ (S.card : ℝ) := by
                exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
              have h3S : (3 : ℝ) ^ (-(K : ℤ)) ≤ (3 : ℝ) ^ (-(S.card : ℤ)) :=
                zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by have := (Finset.mem_filter.mp hS).2; omega)
              apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
              have h3nn : 0 ≤ (3 : ℝ) ^ (-(S.card : ℤ)) := by positivity
              nlinarith [h3K, h3S, h1S]
        _ ≤ ∑ S : Finset (Fin N), (S.card : ℝ) * (3 : ℝ) ^ (-(S.card : ℤ)) * (fourier f S) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ ≤ Real.sqrt ℓ * (I / 4) := hweighted_sum
    have hsqrt_eq : Real.sqrt ℓ = ℓ ^ ((1 : ℝ) / 4) * ℓ ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hℓ_pos, Real.sqrt_eq_rpow]; norm_num
    rw [hsqrt_eq] at hmul
    have hpos : 0 < ℓ ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hℓ_pos _
    nlinarith
  have hhigh_bd : ∑ S ∈ high, (fourier f S) ^ 2 ≤ (I / 4) * (4 * Real.log 3 / Real.log (1 / ℓ)) := by
    have hmul : ((K : ℝ) + 1) * ∑ S ∈ high, (fourier f S) ^ 2 ≤ I / 4 := by
      rw [Finset.mul_sum, ← hlevel_sum]
      calc ∑ S ∈ high, ((K : ℝ) + 1) * (fourier f S) ^ 2
          ≤ ∑ S ∈ high, (S.card : ℝ) * (fourier f S) ^ 2 :=
            Finset.sum_le_sum fun S hS => by
              have hgt : (K : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hS).2
              exact mul_le_mul_of_nonneg_right hgt (sq_nonneg _)
        _ ≤ ∑ S : Finset (Fin N), (S.card : ℝ) * (fourier f S) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    have h1 : (Real.log (1 / ℓ) / (4 * Real.log 3)) * ∑ S ∈ high, (fourier f S) ^ 2 ≤ I / 4 := by
      have hsum_nn : 0 ≤ ∑ S ∈ high, (fourier f S) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [hK_gt, hmul]
    rw [show (I / 4) * (4 * Real.log 3 / Real.log (1 / ℓ)) = (I / 4) / (Real.log (1 / ℓ) / (4 * Real.log 3)) by
      field_simp]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  linarith

end Cube

end FkSlab


/-! ## Part 2: Sequential-sampling FK sharp-threshold `\eqref{bool}` and level-set `\eqref{level}` -/

namespace FkSlab.FinGraph

open scoped BigOperators
open Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Conditional FK probability of `ω e = true` given `ω` agrees with `σ` on `Q`. -/
noncomputable def condEdgeProbXi (G : FinGraph V E) (ξ : Setoid V) (p q : ℝ)
    (Q : Finset E) (σ : Config E) (e : E) : ℝ :=
  (∑ ω : Config E, if (∀ e' ∈ Q, ω e' = σ e') ∧ ω e = true then G.fkWeight ξ p q ω else 0) /
  (∑ ω : Config E, if ∀ e' ∈ Q, ω e' = σ e' then G.fkWeight ξ p q ω else 0)

/-- Denominator of `condEdgeProbXi` is strictly positive for `p ∈ (0, 1)`, `q > 0`. -/
lemma condEdgeZ_pos (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (Q : Finset E) (σ : Config E) :
    0 < ∑ ω : Config E, if ∀ e' ∈ Q, ω e' = σ e' then G.fkWeight ξ p q ω else 0 := by
  have hσ_pos : 0 < G.fkWeight ξ p q σ := G.fkWeight_pos ξ hp0 hp1 hq σ
  have hle : G.fkWeight ξ p q σ ≤
      ∑ ω : Config E, if ∀ e' ∈ Q, ω e' = σ e' then G.fkWeight ξ p q ω else 0 := by
    have hs := Finset.single_le_sum
      (f := fun ω : Config E => if ∀ e' ∈ Q, ω e' = σ e' then G.fkWeight ξ p q ω else 0)
      (fun ω _ => by
        by_cases hm : ∀ e' ∈ Q, ω e' = σ e'
        · rw [if_pos hm]; exact G.fkWeight_nonneg ξ hp0.le hp1.le hq.le ω
        · rw [if_neg hm])
      (Finset.mem_univ σ)
    rwa [if_pos (fun _ _ => rfl)] at hs
  exact lt_of_lt_of_le hσ_pos hle

/-- Finite-energy bounds on conditional edge probability:
`p / (p + q * (1 - p)) ≤ condEdgeProbXi ξ p q Q σ e ≤ p` for `e ∉ Q`, `q ≥ 1`. -/
lemma condEdgeProbXi_bounds (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {Q : Finset E} (σ : Config E) {e : E} (he : e ∉ Q) :
    p / (p + q * (1 - p)) ≤ G.condEdgeProbXi ξ p q Q σ e ∧
    G.condEdgeProbXi ξ p q Q σ e ≤ p := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  set N1 := ∑ ω : Config E, if (∀ e' ∈ Q, ω e' = σ e') ∧ ω e = true then G.fkWeight ξ p q ω else 0
  set N0 := ∑ ω : Config E, if (∀ e' ∈ Q, ω e' = σ e') ∧ ω e = false then G.fkWeight ξ p q ω else 0
  set Z := ∑ ω : Config E, if ∀ e' ∈ Q, ω e' = σ e' then G.fkWeight ξ p q ω else 0
  have hZ_eq : Z = N1 + N0 := by
    dsimp only [Z, N1, N0]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hm : ∀ e' ∈ Q, ω e' = σ e'
    · cases hωe : ω e <;> simp [hm, hωe]
    · simp [hm]
  have hZ_pos : 0 < Z := G.condEdgeZ_pos ξ hp0 hp1 hq0 Q σ
  have hN0_nn : 0 ≤ N0 := Finset.sum_nonneg fun ω _ => by
    split_ifs
    · exact G.fkWeight_nonneg ξ hp0.le hp1.le hq0.le ω
    · exact le_rfl
  -- Bijection ω ↦ flipTo ω e false maps {ω_Q = σ_Q, ω_e = true} to {ω_Q = σ_Q, ω_e = false}.
  have hratio_eq : N1 = ∑ ω : Config E,
      if (∀ e' ∈ Q, ω e' = σ e') ∧ ω e = false then G.fkWeight ξ p q (flipTo ω e true) else 0 := by
    dsimp only [N1]
    have hbij : ∀ (g : Config E → ℝ),
        (∑ ω : Config E, if (∀ e' ∈ Q, ω e' = σ e') ∧ ω e = true then g ω else 0) =
        ∑ ω : Config E, if (∀ e' ∈ Q, ω e' = σ e') ∧ ω e = false then g (flipTo ω e true) else 0 := by
      intro g
      let sw : Config E ≃ Config E :=
        { toFun := fun ω => flipTo ω e (!ω e)
          invFun := fun ω => flipTo ω e (!ω e)
          left_inv := fun ω => by funext e'; by_cases h : e' = e <;> simp [flipTo, h, Function.update]
          right_inv := fun ω => by funext e'; by_cases h : e' = e <;> simp [flipTo, h, Function.update] }
      rw [← Equiv.sum_comp sw]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hQ_iff : (∀ e' ∈ Q, sw ω e' = σ e') ↔ (∀ e' ∈ Q, ω e' = σ e') := by
        constructor <;> intro h e' he'
        · have hne : e' ≠ e := fun heq => he (heq ▸ he')
          simpa [sw, flipTo, Function.update_of_ne hne] using h e' he'
        · have hne : e' ≠ e := fun heq => he (heq ▸ he')
          simpa [sw, flipTo, Function.update_of_ne hne] using h e' he'
      have he_eq : sw ω e = !ω e := by simp [sw, flipTo]
      by_cases hm : ∀ e' ∈ Q, ω e' = σ e'
      · cases hωe : ω e
        · have hsw_eq : sw ω = flipTo ω e true := by
            funext e'; by_cases h : e' = e <;> simp [sw, flipTo, h, hωe, Function.update]
          have h1 : (∀ e' ∈ Q, sw ω e' = σ e') ∧ sw ω e = true :=
            ⟨hQ_iff.mpr hm, by rw [he_eq, hωe]; rfl⟩
          rw [if_pos h1, if_pos ⟨hm, rfl⟩, hsw_eq]
        · have h1 : ¬ ((∀ e' ∈ Q, sw ω e' = σ e') ∧ sw ω e = true) := by
            rintro ⟨_, hh⟩; rw [he_eq, hωe] at hh; cases hh
          rw [if_neg h1, if_neg (by simp)]
      · simp [show ¬ ∀ e' ∈ Q, sw ω e' = σ e' from fun h => hm (hQ_iff.mp h), hm]
    exact hbij (G.fkWeight ξ p q)
  -- For every ω with ω e = false: (p / (q * (1 - p))) * w(ω) ≤ w(flipTo ω e true) ≤ (p / (1 - p)) * w(ω).
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hflip_false : ∀ ω : Config E, ω e = false → flipTo ω e false = ω := fun ω h => by
    funext e'; by_cases heq : e' = e <;> simp [flipTo, heq, h, Function.update]
  have hN1_lo : (p / (q * (1 - p))) * N0 ≤ N1 := by
    rw [hratio_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : (∀ e' ∈ Q, ω e' = σ e') ∧ ω e = false
    · rw [if_pos h, if_pos h]
      have hw := G.fkWeight_ratio_flip ξ hp0 hp1 hq0 ω e
      rw [hflip_false ω h.2] at hw
      have hw_pos : 0 < G.fkWeight ξ p q ω := G.fkWeight_pos ξ hp0 hp1 hq0 ω
      have hge : p / (q * (1 - p)) ≤ G.fkWeight ξ p q (flipTo ω e true) / G.fkWeight ξ p q ω := by
        rw [hw]; split_ifs
        · rw [div_le_div_iff₀ (mul_pos hq0 h1p) h1p]
          have : 0 ≤ p * (1 - p) := mul_nonneg hp0.le h1p.le; nlinarith
        · exact le_rfl
      exact (le_div_iff₀ hw_pos).mp hge
    · rw [if_neg h, if_neg h, mul_zero]
  have hN1_hi : N1 ≤ (p / (1 - p)) * N0 := by
    rw [hratio_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : (∀ e' ∈ Q, ω e' = σ e') ∧ ω e = false
    · rw [if_pos h, if_pos h]
      have hw := G.fkWeight_ratio_flip ξ hp0 hp1 hq0 ω e
      rw [hflip_false ω h.2] at hw
      have hw_pos : 0 < G.fkWeight ξ p q ω := G.fkWeight_pos ξ hp0 hp1 hq0 ω
      have hle : G.fkWeight ξ p q (flipTo ω e true) / G.fkWeight ξ p q ω ≤ p / (1 - p) := by
        rw [hw]; split_ifs
        · exact le_rfl
        · rw [div_le_div_iff₀ (mul_pos hq0 h1p) h1p]
          have : 0 ≤ p * (1 - p) := mul_nonneg hp0.le h1p.le; nlinarith
      exact (div_le_iff₀ hw_pos).mp hle
    · rw [if_neg h, if_neg h, mul_zero]
  change p / (p + q * (1 - p)) ≤ N1 / Z ∧ N1 / Z ≤ p
  have hden_pos : 0 < p + q * (1 - p) := by nlinarith
  constructor
  · rw [div_le_div_iff₀ hden_pos hZ_pos, hZ_eq]
    have hmul : p * N0 ≤ q * (1 - p) * N1 := by
      have h1 := mul_le_mul_of_nonneg_left hN1_lo (mul_pos hq0 h1p).le
      have h2 : q * (1 - p) * (p / (q * (1 - p)) * N0) = p * N0 := by field_simp
      linarith
    nlinarith
  · rw [div_le_iff₀ hZ_pos, hZ_eq]
    have hmul : (1 - p) * N1 ≤ p * N0 := by
      have h1 := mul_le_mul_of_nonneg_left hN1_hi h1p.le
      have h2 : (1 - p) * (p / (1 - p) * N0) = p * N0 := by field_simp
      linarith
    nlinarith

/-- Monotonicity of `condEdgeProbXi` in the conditioning configuration `σ` on `Q`. -/
lemma condEdgeProbXi_mono (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (Q : Finset E) {σ₁ σ₂ : Config E}
    (hσ : ∀ e' ∈ Q, σ₁ e' = true → σ₂ e' = true) (e : E) :
    G.condEdgeProbXi ξ p q Q σ₁ e ≤ G.condEdgeProbXi ξ p q Q σ₂ e := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let μ (σ : Config E) (ω : Config E) : ℝ :=
    (if ∀ e' ∈ Q, ω e' = σ e' then G.fkWeight ξ p q ω else 0) /
    (∑ ω' : Config E, if ∀ e' ∈ Q, ω' e' = σ e' then G.fkWeight ξ p q ω' else 0)
  have hZ1 := G.condEdgeZ_pos ξ hp0 hp1 hq0 Q σ₁
  have hZ2 := G.condEdgeZ_pos ξ hp0 hp1 hq0 Q σ₂
  have hnn : ∀ σ ω, 0 ≤ μ σ ω := fun σ ω =>
    div_nonneg (by split_ifs; exact G.fkWeight_nonneg ξ hp0.le hp1.le hq0.le ω; exact le_rfl)
      (G.condEdgeZ_pos ξ hp0 hp1 hq0 Q σ).le
  have hsum : ∀ σ, ∑ ω : Config E, μ σ ω = 1 := fun σ => by
    dsimp only [μ]; rw [← Finset.sum_div, div_self (G.condEdgeZ_pos ξ hp0 hp1 hq0 Q σ).ne']
  have hholley : ∀ ω₁ ω₂ : Config E,
      μ σ₁ ω₁ * μ σ₂ ω₂ ≤ μ σ₂ (cfgMax ω₁ ω₂) * μ σ₁ (cfgMin ω₁ ω₂) := by
    intro ω₁ ω₂; dsimp only [μ]
    rw [div_mul_div_comm, div_mul_div_comm]; nth_rw 2 [mul_comm (∑ ω', _)]
    apply div_le_div_of_nonneg_right _ (mul_pos hZ1 hZ2).le
    by_cases hm1 : ∀ e' ∈ Q, ω₁ e' = σ₁ e'
    · by_cases hm2 : ∀ e' ∈ Q, ω₂ e' = σ₂ e'
      · have hmax : ∀ e' ∈ Q, cfgMax ω₁ ω₂ e' = σ₂ e' := fun e' he' => by
          simp only [cfgMax, hm1 e' he', hm2 e' he']
          cases h1 : σ₁ e' <;> cases h2 : σ₂ e'
          · rfl
          · rfl
          · exact (Bool.false_ne_true (h2.symm.trans (hσ e' he' h1))).elim
          · rfl
        have hmin : ∀ e' ∈ Q, cfgMin ω₁ ω₂ e' = σ₁ e' := fun e' he' => by
          simp only [cfgMin, hm1 e' he', hm2 e' he']
          cases h1 : σ₁ e' <;> cases h2 : σ₂ e'
          · rfl
          · rfl
          · exact (Bool.false_ne_true (h2.symm.trans (hσ e' he' h1))).elim
          · rfl
        rw [if_pos hm1, if_pos hm2, if_pos hmax, if_pos hmin]
        exact G.fkWeight_holley le_rfl hp0 le_rfl hp1 hq ω₁ ω₂
      · rw [if_neg hm2, mul_zero]
        exact mul_nonneg (by split_ifs; exact G.fkWeight_nonneg ξ hp0.le hp1.le hq0.le _; exact le_rfl)
          (by split_ifs; exact G.fkWeight_nonneg ξ hp0.le hp1.le hq0.le _; exact le_rfl)
    · rw [if_neg hm1, zero_mul]
      exact mul_nonneg (by split_ifs; exact G.fkWeight_nonneg ξ hp0.le hp1.le hq0.le _; exact le_rfl)
        (by split_ifs; exact G.fkWeight_nonneg ξ hp0.le hp1.le hq0.le _; exact le_rfl)
  have hf_inc : IsIncreasing (fun ω : Config E => if ω e = true then (1 : ℝ) else 0) := fun ω₁ ω₂ hle => by
    dsimp only
    by_cases h1 : ω₁ e = true
    · rw [if_pos h1, if_pos (hle e h1)]
    · rw [if_neg h1]; split_ifs <;> norm_num
  have hres := holley_inequality (hnn σ₁) (hnn σ₂) (hsum σ₁) (hsum σ₂) hholley hf_inc
  have heq : ∀ σ, (∑ ω : Config E, μ σ ω * (if ω e = true then 1 else 0)) =
      G.condEdgeProbXi ξ p q Q σ e := fun σ => by
    dsimp only [μ, condEdgeProbXi]; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hm : ∀ e' ∈ Q, ω e' = σ e'
    · by_cases he' : ω e = true <;> simp [hm, he']
    · simp [hm]
  rwa [heq σ₁, heq σ₂] at hres

/-- Helper: conditional expectation of `f` given `ω` matches `σ` on `Q`. -/
noncomputable def condExpectXi (G : FinGraph V E) (ξ : Setoid V) (p q : ℝ)
    (Q : Finset E) (σ : Config E) (f : Config E → ℝ) : ℝ :=
  (∑ ω : Config E, if ∀ e' ∈ Q, ω e' = σ e' then G.fkWeight ξ p q ω * f ω else 0) /
  (∑ ω : Config E, if ∀ e' ∈ Q, ω e' = σ e' then G.fkWeight ξ p q ω else 0)

/-- Law of total expectation for `condExpectXi` when querying `e ∉ Q`. -/
lemma condExpectXi_query (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    {Q : Finset E} (σ : Config E) {e : E} (he : e ∉ Q) (f : Config E → ℝ) :
    G.condExpectXi ξ p q Q σ f =
      G.condEdgeProbXi ξ p q Q σ e * G.condExpectXi ξ p q (insert e Q) (flipTo σ e true) f +
      (1 - G.condEdgeProbXi ξ p q Q σ e) * G.condExpectXi ξ p q (insert e Q) (flipTo σ e false) f := by
  have hmatch_b : ∀ (b : Bool) (ω : Config E), (∀ e' ∈ insert e Q, ω e' = flipTo σ e b e') ↔
      (∀ e' ∈ Q, ω e' = σ e') ∧ ω e = b := fun b ω => by
    constructor
    · intro h
      refine ⟨fun e' he' => ?_, by simpa [flipTo] using h e (Finset.mem_insert_self e Q)⟩
      have hne : e' ≠ e := fun h' => he (h' ▸ he')
      simpa [flipTo, Function.update_of_ne hne] using h e' (Finset.mem_insert_of_mem he')
    · rintro ⟨hQ, hbe⟩ e' he'
      rcases Finset.mem_insert.mp he' with rfl | hmem
      · simpa [flipTo] using hbe
      · have hne : e' ≠ e := fun h' => he (h' ▸ hmem)
        simpa [flipTo, Function.update_of_ne hne] using hQ e' hmem
  set Z := ∑ ω : Config E, if ∀ e' ∈ Q, ω e' = σ e' then G.fkWeight ξ p q ω else 0
  set Zt := ∑ ω : Config E, if ∀ e' ∈ insert e Q, ω e' = flipTo σ e true e' then G.fkWeight ξ p q ω else 0
  set Zf := ∑ ω : Config E, if ∀ e' ∈ insert e Q, ω e' = flipTo σ e false e' then G.fkWeight ξ p q ω else 0
  have hZ_pos : 0 < Z := G.condEdgeZ_pos ξ hp0 hp1 hq Q σ
  have hZt_pos : 0 < Zt := G.condEdgeZ_pos ξ hp0 hp1 hq (insert e Q) (flipTo σ e true)
  have hZf_pos : 0 < Zf := G.condEdgeZ_pos ξ hp0 hp1 hq (insert e Q) (flipTo σ e false)
  have hpe_eq : G.condEdgeProbXi ξ p q Q σ e = Zt / Z := by
    unfold condEdgeProbXi; congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [hmatch_b true ω]
  have hsumZ : Zt + Zf = Z := by
    dsimp only [Zt, Zf, Z]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [hmatch_b true ω, hmatch_b false ω]
    by_cases hQ : ∀ e' ∈ Q, ω e' = σ e'
    · cases hωe : ω e <;> simp [hQ, hωe]
    · simp [hQ]
  have h1pe_eq : 1 - G.condEdgeProbXi ξ p q Q σ e = Zf / Z := by
    rw [hpe_eq]; field_simp; linarith
  rw [h1pe_eq, hpe_eq]; unfold condExpectXi
  have hcancel_t : (Zt / Z) * ((∑ ω, if ∀ e' ∈ insert e Q, ω e' = flipTo σ e true e' then G.fkWeight ξ p q ω * f ω else 0) / Zt) =
      (∑ ω, if ∀ e' ∈ insert e Q, ω e' = flipTo σ e true e' then G.fkWeight ξ p q ω * f ω else 0) / Z := by
    field_simp
  have hcancel_f : (Zf / Z) * ((∑ ω, if ∀ e' ∈ insert e Q, ω e' = flipTo σ e false e' then G.fkWeight ξ p q ω * f ω else 0) / Zf) =
      (∑ ω, if ∀ e' ∈ insert e Q, ω e' = flipTo σ e false e' then G.fkWeight ξ p q ω * f ω else 0) / Z := by
    field_simp
  rw [hcancel_t, hcancel_f, ← add_div]
  congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [hmatch_b true ω, hmatch_b false ω]
  by_cases hQ : ∀ e' ∈ Q, ω e' = σ e'
  · cases hωe : ω e <;> simp [hQ, hωe]
  · simp [hQ]

/-- Monotonicity of `condExpectXi` in `σ` on `Q` for increasing `f`. -/
lemma condExpectXi_mono (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (Q : Finset E) {σ₁ σ₂ : Config E}
    (hσ : ∀ e' ∈ Q, σ₁ e' = true → σ₂ e' = true)
    {f : Config E → ℝ} (hf : IsIncreasing f) :
    G.condExpectXi ξ p q Q σ₁ f ≤ G.condExpectXi ξ p q Q σ₂ f := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let μ (σ : Config E) (ω : Config E) : ℝ :=
    (if ∀ e' ∈ Q, ω e' = σ e' then G.fkWeight ξ p q ω else 0) /
    (∑ ω' : Config E, if ∀ e' ∈ Q, ω' e' = σ e' then G.fkWeight ξ p q ω' else 0)
  have hZ1 := G.condEdgeZ_pos ξ hp0 hp1 hq0 Q σ₁
  have hZ2 := G.condEdgeZ_pos ξ hp0 hp1 hq0 Q σ₂
  have hnn : ∀ σ ω, 0 ≤ μ σ ω := fun σ ω =>
    div_nonneg (by split_ifs; exact G.fkWeight_nonneg ξ hp0.le hp1.le hq0.le ω; exact le_rfl)
      (G.condEdgeZ_pos ξ hp0 hp1 hq0 Q σ).le
  have hsum : ∀ σ, ∑ ω : Config E, μ σ ω = 1 := fun σ => by
    dsimp only [μ]; rw [← Finset.sum_div, div_self (G.condEdgeZ_pos ξ hp0 hp1 hq0 Q σ).ne']
  have hholley : ∀ ω₁ ω₂ : Config E,
      μ σ₁ ω₁ * μ σ₂ ω₂ ≤ μ σ₂ (cfgMax ω₁ ω₂) * μ σ₁ (cfgMin ω₁ ω₂) := by
    intro ω₁ ω₂; dsimp only [μ]
    rw [div_mul_div_comm, div_mul_div_comm]; nth_rw 2 [mul_comm (∑ ω', _)]
    apply div_le_div_of_nonneg_right _ (mul_pos hZ1 hZ2).le
    by_cases hm1 : ∀ e' ∈ Q, ω₁ e' = σ₁ e'
    · by_cases hm2 : ∀ e' ∈ Q, ω₂ e' = σ₂ e'
      · have hmax : ∀ e' ∈ Q, cfgMax ω₁ ω₂ e' = σ₂ e' := fun e' he' => by
          simp only [cfgMax, hm1 e' he', hm2 e' he']
          cases h1 : σ₁ e' <;> cases h2 : σ₂ e'
          · rfl
          · rfl
          · exact (Bool.false_ne_true (h2.symm.trans (hσ e' he' h1))).elim
          · rfl
        have hmin : ∀ e' ∈ Q, cfgMin ω₁ ω₂ e' = σ₁ e' := fun e' he' => by
          simp only [cfgMin, hm1 e' he', hm2 e' he']
          cases h1 : σ₁ e' <;> cases h2 : σ₂ e'
          · rfl
          · rfl
          · exact (Bool.false_ne_true (h2.symm.trans (hσ e' he' h1))).elim
          · rfl
        rw [if_pos hm1, if_pos hm2, if_pos hmax, if_pos hmin]
        exact G.fkWeight_holley le_rfl hp0 le_rfl hp1 hq ω₁ ω₂
      · rw [if_neg hm2, mul_zero]
        exact mul_nonneg (by split_ifs; exact G.fkWeight_nonneg ξ hp0.le hp1.le hq0.le _; exact le_rfl)
          (by split_ifs; exact G.fkWeight_nonneg ξ hp0.le hp1.le hq0.le _; exact le_rfl)
    · rw [if_neg hm1, zero_mul]
      exact mul_nonneg (by split_ifs; exact G.fkWeight_nonneg ξ hp0.le hp1.le hq0.le _; exact le_rfl)
        (by split_ifs; exact G.fkWeight_nonneg ξ hp0.le hp1.le hq0.le _; exact le_rfl)
  have hres := holley_inequality (hnn σ₁) (hnn σ₂) (hsum σ₁) (hsum σ₂) hholley hf
  have heq : ∀ σ, (∑ ω : Config E, μ σ ω * f ω) = G.condExpectXi ξ p q Q σ f := fun σ => by
    dsimp only [μ, condExpectXi]; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hm : ∀ e' ∈ Q, ω e' = σ e'
    · rw [if_pos hm, if_pos hm]; ring
    · rw [if_neg hm, if_neg hm]; ring
  rwa [heq σ₁, heq σ₂] at hres

private lemma tendsto_sum_local {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ → ℝ) (g : α → ℝ)
    (h : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds (g a))) :
    Filter.Tendsto (fun n => ∑ a ∈ s, f a n) Filter.atTop (nhds (∑ a ∈ s, g a)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma tendsto_prod_local {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ → ℝ) (g : α → ℝ)
    (h : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds (g a))) :
    Filter.Tendsto (fun n => ∏ a ∈ s, f a n) Filter.atTop (nhds (∏ a ∈ s, g a)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

set_option maxHeartbeats 800000 in
/-- Exact finite-volume FK sharp-threshold inequality `\eqref{bool}`:
for any finite graph `G` with boundary condition `ξ`, `q ≥ 1`, `p ∈ [p_-, p_+] ⊂ (0, 1)`,
an edge ordering `ord : Fin m ≃ E` (with `m = Fintype.card E`), a prefix length `r ≤ m`,
and an increasing Boolean event `A : Config E → Bool` depending only on the first `r` edges:
if `a := max_{k < r} cov(1_A, ω_{ord k})` satisfies `0 < a` and `a` is small enough
(`2 * a / c_fe < 1` and `(2 * a / c_fe)^(1/4) ≤ 4 * log 3 / log(c_fe / (2 * a))` and `4 * a ≤ c_fe ^ 2`),
then
`∑_{e : E} cov(1_A, ω_e) ≥ (c_fe / (16 * log 3)) * var(1_A) * log(1 / a)`,
where `c_fe := (p_- / (p_- + q * (1 - p_-))) * (1 - p_+)`. -/
theorem fk_sharp_threshold (G : FinGraph V E) (ξ : Setoid V) {p q pmin pmax : ℝ}
    (hpm0 : 0 < pmin) (hpm_le : pmin ≤ p) (hp_le : p ≤ pmax) (hpx1 : pmax < 1) (hq : 1 ≤ q)
    {m : ℕ} (ord : Fin m ≃ E) {r : ℕ} (hr : r ≤ m)
    {A : Config E → Bool}
    (hA_inc : ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → A ω₁ = true → A ω₂ = true)
    (hA_pref : ∀ ω₁ ω₂ : Config E, (∀ k : Fin m, k.val < r → ω₁ (ord k) = ω₂ (ord k)) → A ω₁ = A ω₂)
    {a : ℝ} (ha_pos : 0 < a)
    (ha_cov : ∀ k : Fin m, k.val < r →
      G.fkCov ξ p q (fun ω => if A ω = true then 1 else 0) (fun ω => if ω (ord k) = true then 1 else 0) ≤ a)
    (ha_small1 : 2 * a / ((pmin / (pmin + q * (1 - pmin))) * (1 - pmax)) < 1)
    (ha_small2 : (2 * a / ((pmin / (pmin + q * (1 - pmin))) * (1 - pmax))) ^ ((1 : ℝ) / 4) ≤
      4 * Real.log 3 / Real.log (((pmin / (pmin + q * (1 - pmin))) * (1 - pmax)) / (2 * a)))
    (ha_small3 : 4 * a ≤ ((pmin / (pmin + q * (1 - pmin))) * (1 - pmax)) ^ 2) :
    let cfe := (pmin / (pmin + q * (1 - pmin))) * (1 - pmax)
    (cfe / (16 * Real.log 3)) *
      G.fkVar ξ p q (fun ω => if A ω = true then 1 else 0) * Real.log (1 / a) ≤
    ∑ e : E, G.fkCov ξ p q (fun ω => if A ω = true then 1 else 0) (fun ω => if ω e = true then 1 else 0) := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le hpm0 hpm_le
  have hp1 : p < 1 := lt_of_le_of_lt hp_le hpx1
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  set cfe : ℝ := (pmin / (pmin + q * (1 - pmin))) * (1 - pmax)
  have hpm_lt1 : pmin < 1 := lt_of_le_of_lt (hpm_le.trans hp_le) hpx1
  have hcfe_pos : 0 < cfe := by
    dsimp only [cfe]
    have h1 : 0 < pmin + q * (1 - pmin) := by nlinarith
    exact mul_pos (div_pos hpm0 h1) (sub_pos.mpr hpx1)
  have hcfe_le1 : cfe ≤ 1 := by
    dsimp only [cfe]
    have h1 : 0 < pmin + q * (1 - pmin) := by nlinarith
    have h2 : pmin / (pmin + q * (1 - pmin)) ≤ 1 := (div_le_one h1).mpr (by nlinarith)
    nlinarith
  -- Prefix edge set up to index k.
  let pref (k : ℕ) : Finset E := Finset.univ.filter (fun e => (ord.symm e).val < k)
  have hnot_mem_pref : ∀ (k : Fin m), ord k ∉ pref k.val := fun k hk => by
    have := (Finset.mem_filter.mp hk).2; simp at this
  -- Uniform single-edge conditional variance lower bound: `p_k * (1 - p_k) ≥ cfe`.
  have hcond_var_ge : ∀ (k : Fin m) (σ : Config E),
      cfe ≤ G.condEdgeProbXi ξ p q (pref k.val) σ (ord k) *
        (1 - G.condEdgeProbXi ξ p q (pref k.val) σ (ord k)) := fun k σ => by
    have hb := G.condEdgeProbXi_bounds ξ hp0 hp1 hq σ (hnot_mem_pref k)
    have h1 : pmin / (pmin + q * (1 - pmin)) ≤ p / (p + q * (1 - p)) := by
      rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
    have hlo : pmin / (pmin + q * (1 - pmin)) ≤ G.condEdgeProbXi ξ p q (pref k.val) σ (ord k) :=
      h1.trans hb.1
    have hhi : 1 - pmax ≤ 1 - G.condEdgeProbXi ξ p q (pref k.val) σ (ord k) := by linarith [hb.2]
    have hlo_nn : 0 ≤ pmin / (pmin + q * (1 - pmin)) := div_nonneg hpm0.le (by nlinarith)
    have hhi_nn : 0 ≤ 1 - pmax := (sub_pos.mpr hpx1).le
    exact mul_le_mul hlo hhi hhi_nn (hlo_nn.trans hlo)
  -- For every prefix edge k < r, bound `E[Δ_k]` by `cov(1_A, ω_{ord k}) / cfe`.
  let fA : Config E → ℝ := fun ω => if A ω = true then 1 else 0
  have hfA_inc : IsIncreasing fA := fun ω₁ ω₂ hle => by
    dsimp only [fA]
    by_cases h1 : A ω₁ = true
    · rw [if_pos h1, if_pos (hA_inc ω₁ ω₂ hle h1)]
    · rw [if_neg h1]; split_ifs <;> norm_num
  let Δk (k : Fin m) (σ : Config E) : ℝ :=
    G.condExpectXi ξ p q (insert (ord k) (pref k.val)) (flipTo σ (ord k) true) fA -
    G.condExpectXi ξ p q (insert (ord k) (pref k.val)) (flipTo σ (ord k) false) fA
  have hΔk_nn : ∀ (k : Fin m) (σ : Config E), 0 ≤ Δk k σ := fun k σ => by
    dsimp only [Δk]; apply sub_nonneg.mpr
    exact G.condExpectXi_mono ξ hp0 hp1 hq (insert (ord k) (pref k.val))
      (fun e' he' ht => by
        rcases Finset.mem_insert.mp he' with rfl | hm
        · simp [flipTo]
        · have hne : e' ≠ ord k := fun h => hnot_mem_pref k (h ▸ hm)
          simpa [flipTo, Function.update_of_ne hne] using ht) hfA_inc
  have hEΔ_le : ∀ (k : Fin m),
      G.fkExpect ξ p q (Δk k) ≤
        G.fkCov ξ p q fA (fun ω => if ω (ord k) = true then 1 else 0) / cfe := fun k => by
    have hZ_pos : 0 < G.fkZ ξ p q := G.fkZ_pos ξ hp0 hp1 hq0
    -- Total expectation of `fA * (ω_k - p_k) = p_k(1 - p_k) * Δ_k`.
    have hcov_decomp : G.fkCov ξ p q fA (fun ω => if ω (ord k) = true then 1 else 0) =
        G.fkExpect ξ p q (fun ω =>
          G.condEdgeProbXi ξ p q (pref k.val) ω (ord k) *
          (1 - G.condEdgeProbXi ξ p q (pref k.val) ω (ord k)) * Δk k ω) +
        G.fkCov ξ p q (fun ω => G.condExpectXi ξ p q (pref k.val) ω fA)
          (fun ω => G.condEdgeProbXi ξ p q (pref k.val) ω (ord k)) := by
      -- Partition configurations by their prefix equivalence class `τ : {e // e ∈ pref k.val} → Bool`.
      let σext (τ : Config {e : E // e ∈ pref k.val}) : Config E :=
        fun e => if h : e ∈ pref k.val then τ ⟨e, h⟩ else false
      have hcond_eq_σ : ∀ (ω : Config E) (g : Config E → ℝ) (σ : Config E),
          (∀ e' ∈ pref k.val, ω e' = σ e') →
          G.condExpectXi ξ p q (pref k.val) ω g = G.condExpectXi ξ p q (pref k.val) σ g := by
        intro ω g σ hag; unfold condExpectXi
        have hiff : ∀ ω' : Config E, (∀ e' ∈ pref k.val, ω' e' = ω e') ↔ (∀ e' ∈ pref k.val, ω' e' = σ e') :=
          fun ω' => forall₂_congr fun e' he' => by rw [hag e' he']
        congr 1
        · exact Finset.sum_congr rfl fun ω' _ => by simp only [hiff ω']
        · exact Finset.sum_congr rfl fun ω' _ => by simp only [hiff ω']
      have hprob_eq_σ : ∀ (ω σ : Config E),
          (∀ e' ∈ pref k.val, ω e' = σ e') →
          G.condEdgeProbXi ξ p q (pref k.val) ω (ord k) = G.condEdgeProbXi ξ p q (pref k.val) σ (ord k) := by
        intro ω σ hag; unfold condEdgeProbXi
        have hiff : ∀ ω' : Config E, (∀ e' ∈ pref k.val, ω' e' = ω e') ↔ (∀ e' ∈ pref k.val, ω' e' = σ e') :=
          fun ω' => forall₂_congr fun e' he' => by rw [hag e' he']
        congr 1
        · exact Finset.sum_congr rfl fun ω' _ => by simp only [hiff ω']
        · exact Finset.sum_congr rfl fun ω' _ => by simp only [hiff ω']
      have hsum_class : ∀ (g : Config E → ℝ),
          G.fkExpect ξ p q g =
          ∑ τ : Config {e : E // e ∈ pref k.val},
            G.fkEventProb ξ p q (fun ω => ∀ e' ∈ pref k.val, ω e' = σext τ e') *
            G.condExpectXi ξ p q (pref k.val) (σext τ) g := by
        intro g; unfold fkExpect fkEventProb fkProb condExpectXi
        have hpart : ∀ ω : Config E,
            G.fkWeight ξ p q ω / G.fkZ ξ p q * g ω =
            ∑ τ : Config {e : E // e ∈ pref k.val},
              if ∀ e' ∈ pref k.val, ω e' = σext τ e' then
                G.fkWeight ξ p q ω / G.fkZ ξ p q * g ω
              else 0 := fun ω => by
          let τ₀ : Config {e : E // e ∈ pref k.val} := fun e => ω e.1
          rw [Finset.sum_eq_single τ₀]
          · rw [if_pos (fun e he => by simp [τ₀, σext, he])]
          · intro τ _ hne; rw [if_neg]; intro hall; apply hne; funext ⟨e, he⟩
            have := hall e he; simp [σext, he] at this; exact this.symm
          · simp
        rw [show (∑ ω : Config E, G.fkWeight ξ p q ω / G.fkZ ξ p q * g ω) =
            ∑ ω : Config E, ∑ τ : Config {e : E // e ∈ pref k.val},
              if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω / G.fkZ ξ p q * g ω else 0 from
          Finset.sum_congr rfl fun ω _ => hpart ω]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hZτ_ne : (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω else 0) ≠ 0 :=
          (G.condEdgeZ_pos ξ hp0 hp1 hq0 (pref k.val) (σext τ)).ne'
        have hL : (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω / G.fkZ ξ p q * g ω else 0) =
            (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω * g ω else 0) / G.fkZ ξ p q := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
        have hP : (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω / G.fkZ ξ p q else 0) =
            (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω else 0) / G.fkZ ξ p q := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
        dsimp only; rw [hL]
        have hP' : (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω / G.fkZ ξ p q else 0) =
            (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω else 0) / G.fkZ ξ p q := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
        have hmul_eq :
            (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω / G.fkZ ξ p q else 0) *
              ((∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω * g ω else 0) /
               (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω else 0)) =
            (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω * g ω else 0) / G.fkZ ξ p q := by
          rw [hP']; field_simp
        convert hmul_eq.symm using 2
        exact Finset.sum_congr rfl fun ω _ => by congr 1
      -- Tower property: `E[ω_k] = E[p_k]` and `E[fA] = E[E[fA | pref]]`.
      have htower_f : G.fkExpect ξ p q fA =
          G.fkExpect ξ p q (fun ω => G.condExpectXi ξ p q (pref k.val) ω fA) := by
        rw [hsum_class fA, hsum_class (fun ω => G.condExpectXi ξ p q (pref k.val) ω fA)]
        refine Finset.sum_congr rfl fun τ _ => ?_; congr 1
        have hZτ := (G.condEdgeZ_pos ξ hp0 hp1 hq0 (pref k.val) (σext τ)).ne'
        have hnum : ∑ ω : Config E, (if ∀ e' ∈ pref k.val, ω e' = σext τ e' then
              G.fkWeight ξ p q ω * G.condExpectXi ξ p q (pref k.val) ω fA else 0) =
            (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω else 0) *
            G.condExpectXi ξ p q (pref k.val) (σext τ) fA := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases hm : ∀ e' ∈ pref k.val, ω e' = σext τ e'
          · rw [if_pos hm, if_pos hm, hcond_eq_σ ω fA (σext τ) hm]
          · simp [hm]
        change G.condExpectXi ξ p q (pref k.val) (σext τ) fA =
          (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then
            G.fkWeight ξ p q ω * G.condExpectXi ξ p q (pref k.val) ω fA else 0) /
          (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω else 0)
        rw [hnum, mul_div_cancel_left₀ _ hZτ]
      have htower_e : G.fkExpect ξ p q (fun ω => if ω (ord k) = true then 1 else 0) =
          G.fkExpect ξ p q (fun ω => G.condEdgeProbXi ξ p q (pref k.val) ω (ord k)) := by
        rw [hsum_class (fun ω => if ω (ord k) = true then 1 else 0),
            hsum_class (fun ω => G.condEdgeProbXi ξ p q (pref k.val) ω (ord k))]
        refine Finset.sum_congr rfl fun τ _ => ?_; congr 1
        unfold condExpectXi
        have hZτ := (G.condEdgeZ_pos ξ hp0 hp1 hq0 (pref k.val) (σext τ)).ne'
        have hL : (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then
              G.fkWeight ξ p q ω * (if ω (ord k) = true then 1 else 0) else 0) /
            (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω else 0) =
            G.condEdgeProbXi ξ p q (pref k.val) (σext τ) (ord k) := by
          unfold condEdgeProbXi; congr 1
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases hm : ∀ e' ∈ pref k.val, ω e' = σext τ e' <;>
          by_cases he' : ω (ord k) = true <;> simp [hm, he']
        have hR : (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then
              G.fkWeight ξ p q ω * G.condEdgeProbXi ξ p q (pref k.val) ω (ord k) else 0) /
            (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω else 0) =
            G.condEdgeProbXi ξ p q (pref k.val) (σext τ) (ord k) := by
          have : ∑ ω : Config E, (if ∀ e' ∈ pref k.val, ω e' = σext τ e' then
                G.fkWeight ξ p q ω * G.condEdgeProbXi ξ p q (pref k.val) ω (ord k) else 0) =
              (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω else 0) *
              G.condEdgeProbXi ξ p q (pref k.val) (σext τ) (ord k) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases hm : ∀ e' ∈ pref k.val, ω e' = σext τ e'
            · rw [if_pos hm, if_pos hm, hprob_eq_σ ω (σext τ) hm]
            · simp [hm]
          rw [this]; field_simp
        rw [hL, hR]
      -- Difference `E[fA * ω_k] - E[E[fA|pref] * p_k] = E[p_k(1 - p_k) Δ_k]`.
      have hprod_diff : G.fkExpect ξ p q (fun ω => fA ω * if ω (ord k) = true then 1 else 0) -
          G.fkExpect ξ p q (fun ω => G.condExpectXi ξ p q (pref k.val) ω fA *
            G.condEdgeProbXi ξ p q (pref k.val) ω (ord k)) =
          G.fkExpect ξ p q (fun ω => G.condEdgeProbXi ξ p q (pref k.val) ω (ord k) *
            (1 - G.condEdgeProbXi ξ p q (pref k.val) ω (ord k)) * Δk k ω) := by
        rw [hsum_class (fun ω => fA ω * if ω (ord k) = true then 1 else 0),
            hsum_class (fun ω => G.condExpectXi ξ p q (pref k.val) ω fA *
              G.condEdgeProbXi ξ p q (pref k.val) ω (ord k)),
            hsum_class (fun ω => G.condEdgeProbXi ξ p q (pref k.val) ω (ord k) *
              (1 - G.condEdgeProbXi ξ p q (pref k.val) ω (ord k)) * Δk k ω),
            ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← mul_sub]; congr 1
        have hZτ_ne := (G.condEdgeZ_pos ξ hp0 hp1 hq0 (pref k.val) (σext τ)).ne'
        have h1 : G.condExpectXi ξ p q (pref k.val) (σext τ) (fun ω => fA ω * if ω (ord k) = true then 1 else 0) =
            G.condEdgeProbXi ξ p q (pref k.val) (σext τ) (ord k) *
            G.condExpectXi ξ p q (insert (ord k) (pref k.val)) (flipTo (σext τ) (ord k) true) fA := by
          rw [G.condExpectXi_query ξ hp0 hp1 hq0 (σext τ) (hnot_mem_pref k)]
          have h0 : G.condExpectXi ξ p q (insert (ord k) (pref k.val)) (flipTo (σext τ) (ord k) false)
              (fun ω => fA ω * if ω (ord k) = true then 1 else 0) = 0 := by
            unfold condExpectXi; rw [div_eq_zero_iff]; left
            refine Finset.sum_eq_zero fun ω _ => ?_
            by_cases hm : ∀ e' ∈ insert (ord k) (pref k.val), ω e' = flipTo (σext τ) (ord k) false e'
            · have hf : ω (ord k) = false := by
                have := hm (ord k) (Finset.mem_insert_self _ _); simpa [flipTo] using this
              rw [if_pos hm]; dsimp only; rw [if_neg (by simp [hf]), mul_zero, mul_zero]
            · rw [if_neg hm]
          have h1' : G.condExpectXi ξ p q (insert (ord k) (pref k.val)) (flipTo (σext τ) (ord k) true)
              (fun ω => fA ω * if ω (ord k) = true then 1 else 0) =
              G.condExpectXi ξ p q (insert (ord k) (pref k.val)) (flipTo (σext τ) (ord k) true) fA := by
            unfold condExpectXi; congr 1
            refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases hm : ∀ e' ∈ insert (ord k) (pref k.val), ω e' = flipTo (σext τ) (ord k) true e'
            · have ht : ω (ord k) = true := by
                have := hm (ord k) (Finset.mem_insert_self _ _); simpa [flipTo] using this
              rw [if_pos hm, if_pos hm]; dsimp only; rw [if_pos ht, mul_one]
            · rw [if_neg hm, if_neg hm]
          rw [h0, h1', mul_zero, add_zero]
        have h2 : G.condExpectXi ξ p q (pref k.val) (σext τ)
              (fun ω => G.condExpectXi ξ p q (pref k.val) ω fA *
                G.condEdgeProbXi ξ p q (pref k.val) ω (ord k)) =
            G.condExpectXi ξ p q (pref k.val) (σext τ) fA *
              G.condEdgeProbXi ξ p q (pref k.val) (σext τ) (ord k) := by
          unfold condExpectXi
          have hnum : ∑ ω : Config E, (if ∀ e' ∈ pref k.val, ω e' = σext τ e' then
                G.fkWeight ξ p q ω * (G.condExpectXi ξ p q (pref k.val) ω fA *
                  G.condEdgeProbXi ξ p q (pref k.val) ω (ord k)) else 0) =
              (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω else 0) *
              (G.condExpectXi ξ p q (pref k.val) (σext τ) fA *
                G.condEdgeProbXi ξ p q (pref k.val) (σext τ) (ord k)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases hm : ∀ e' ∈ pref k.val, ω e' = σext τ e'
            · rw [if_pos hm, if_pos hm, hcond_eq_σ ω fA (σext τ) hm, hprob_eq_σ ω (σext τ) hm]
            · simp [hm]
          change (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then
              G.fkWeight ξ p q ω * (G.condExpectXi ξ p q (pref k.val) ω fA *
                G.condEdgeProbXi ξ p q (pref k.val) ω (ord k)) else 0) /
            (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω else 0) = _
          rw [hnum, mul_div_cancel_left₀ _ hZτ_ne]; unfold condExpectXi; rfl
        have h3 : G.condExpectXi ξ p q (pref k.val) (σext τ)
              (fun ω => G.condEdgeProbXi ξ p q (pref k.val) ω (ord k) *
                (1 - G.condEdgeProbXi ξ p q (pref k.val) ω (ord k)) * Δk k ω) =
            G.condEdgeProbXi ξ p q (pref k.val) (σext τ) (ord k) *
              (1 - G.condEdgeProbXi ξ p q (pref k.val) (σext τ) (ord k)) * Δk k (σext τ) := by
          have hΔ_eq : ∀ ω, (∀ e' ∈ pref k.val, ω e' = σext τ e') → Δk k ω = Δk k (σext τ) := fun ω hm => by
            dsimp only [Δk]
            have hf_eq : ∀ b : Bool,
                G.condExpectXi ξ p q (insert (ord k) (pref k.val)) (flipTo ω (ord k) b) fA =
                G.condExpectXi ξ p q (insert (ord k) (pref k.val)) (flipTo (σext τ) (ord k) b) fA := fun b => by
              unfold condExpectXi
              have hiff : ∀ ω' : Config E, (∀ e' ∈ insert (ord k) (pref k.val), ω' e' = flipTo ω (ord k) b e') ↔
                  (∀ e' ∈ insert (ord k) (pref k.val), ω' e' = flipTo (σext τ) (ord k) b e') :=
                fun ω' => forall₂_congr fun e' he' => by
                  rcases Finset.mem_insert.mp he' with rfl | hmem
                  · simp [flipTo]
                  · have hne : e' ≠ ord k := fun h => hnot_mem_pref k (h ▸ hmem)
                    simp [flipTo, Function.update_of_ne hne, hm e' hmem]
              congr 1
              · exact Finset.sum_congr rfl fun ω' _ => by simp only [hiff ω']
              · exact Finset.sum_congr rfl fun ω' _ => by simp only [hiff ω']
            rw [hf_eq true, hf_eq false]
          unfold condExpectXi
          have : ∑ ω : Config E, (if ∀ e' ∈ pref k.val, ω e' = σext τ e' then
                G.fkWeight ξ p q ω * (G.condEdgeProbXi ξ p q (pref k.val) ω (ord k) *
                  (1 - G.condEdgeProbXi ξ p q (pref k.val) ω (ord k)) * Δk k ω) else 0) =
              (∑ ω : Config E, if ∀ e' ∈ pref k.val, ω e' = σext τ e' then G.fkWeight ξ p q ω else 0) *
              (G.condEdgeProbXi ξ p q (pref k.val) (σext τ) (ord k) *
                (1 - G.condEdgeProbXi ξ p q (pref k.val) (σext τ) (ord k)) * Δk k (σext τ)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases hm : ∀ e' ∈ pref k.val, ω e' = σext τ e'
            · rw [if_pos hm, if_pos hm, hprob_eq_σ ω (σext τ) hm, hΔ_eq ω hm]
            · simp [hm]
          rw [this]; field_simp
        rw [h1, h2, h3, G.condExpectXi_query ξ hp0 hp1 hq0 (σext τ) (hnot_mem_pref k) fA]
        dsimp only [Δk]; ring
      unfold fkCov; rw [htower_f, htower_e] at *; linarith [hprod_diff]
    have hfkg_pref : 0 ≤ G.fkCov ξ p q (fun ω => G.condExpectXi ξ p q (pref k.val) ω fA)
        (fun ω => G.condEdgeProbXi ξ p q (pref k.val) ω (ord k)) :=
      G.fk_fkg ξ hp0.le hp1.le hq
        (fun ω₁ ω₂ hle => G.condExpectXi_mono ξ hp0 hp1 hq (pref k.val) (fun e' _ => hle e') hfA_inc)
        (fun ω₁ ω₂ hle => G.condEdgeProbXi_mono ξ hp0 hp1 hq (pref k.val) (fun e' _ => hle e') (ord k))
    have hlow : cfe * G.fkExpect ξ p q (Δk k) ≤
        G.fkExpect ξ p q (fun ω =>
          G.condEdgeProbXi ξ p q (pref k.val) ω (ord k) *
          (1 - G.condEdgeProbXi ξ p q (pref k.val) ω (ord k)) * Δk k ω) := by
      unfold fkExpect; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hprob_nn := G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω
      have hv := hcond_var_ge k ω
      have hd := hΔk_nn k ω
      have h1 : cfe * Δk k ω ≤
          G.condEdgeProbXi ξ p q (pref k.val) ω (ord k) *
          (1 - G.condEdgeProbXi ξ p q (pref k.val) ω (ord k)) * Δk k ω :=
        mul_le_mul_of_nonneg_right hv hd
      have h2 := mul_le_mul_of_nonneg_left h1 hprob_nn
      linarith
    exact (le_div_iff₀ hcfe_pos).mpr (by linarith)
  -- For M ≥ 1, define the M-bit dyadic sequential sampler on `Cube.Space (m * M)`.
  -- Index bit `(k, b)` as `⟨k.val * M + b.val, ...⟩ : Fin (m * M)`.
  let uVal (M : ℕ) (x : Cube.Space (m * M)) (k : Fin m) : ℝ :=
    ∑ b : Fin M, if x ⟨k.val * M + b.val, by
      have hk := k.isLt; have hb := b.isLt
      calc k.val * M + b.val < k.val * M + M := Nat.add_lt_add_left hb _
        _ = (k.val + 1) * M := by ring
        _ ≤ m * M := Nat.mul_le_mul_right M hk⟩ = true then ((2 : ℝ) ^ (b.val + 1))⁻¹ else 0
  have huVal_mono : ∀ (M : ℕ) (x₁ x₂ : Cube.Space (m * M)) (k : Fin m),
      (∀ i, x₁ i = true → x₂ i = true) → uVal M x₁ k ≤ uVal M x₂ k := fun M x₁ x₂ k hle => by
    apply Finset.sum_le_sum; intro b _
    let idx : Fin (m * M) := ⟨k.val * M + b.val, by
      have hk := k.isLt; have hb := b.isLt
      calc k.val * M + b.val < k.val * M + M := Nat.add_lt_add_left hb _
        _ = (k.val + 1) * M := by ring
        _ ≤ m * M := Nat.mul_le_mul_right M hk⟩
    change (if x₁ idx = true then ((2 : ℝ) ^ (b.val + 1))⁻¹ else 0) ≤
      (if x₂ idx = true then ((2 : ℝ) ^ (b.val + 1))⁻¹ else 0)
    by_cases h1 : x₁ idx = true
    · rw [if_pos h1, if_pos (hle idx h1)]
    · rw [if_neg h1]; split_ifs <;> positivity
  -- Recursively sample edges `ord 0, ord 1, ..., ord (m - 1)` from `uVal M x`.
  let seqAux (M : ℕ) (x : Cube.Space (m * M)) : ℕ → Config E :=
    Nat.rec (fun _ => false) fun j prev =>
      if hj : j < m then
        let k : Fin m := ⟨j, hj⟩
        let pk := G.condEdgeProbXi ξ p q (pref j) prev (ord k)
        flipTo prev (ord k) (decide (1 - pk ≤ uVal M x k))
      else prev
  have hseqAux_succ : ∀ (M : ℕ) (x : Cube.Space (m * M)) (j : ℕ),
      seqAux M x (j + 1) =
        if hj : j < m then
          flipTo (seqAux M x j) (ord ⟨j, hj⟩)
            (decide (1 - G.condEdgeProbXi ξ p q (pref j) (seqAux M x j) (ord ⟨j, hj⟩) ≤ uVal M x ⟨j, hj⟩))
        else seqAux M x j := fun _ _ _ => rfl
  let seqSample (M : ℕ) (x : Cube.Space (m * M)) : Config E := seqAux M x m
  -- Prefix invariance: `seqAux M x j` agrees with `seqSample M x` on `pref j`.
  have hseq_pref : ∀ (M : ℕ) (x : Cube.Space (m * M)) (j₁ j₂ : ℕ), j₁ ≤ j₂ →
      ∀ e ∈ pref j₁, seqAux M x j₂ e = seqAux M x j₁ e := by
    intro M x j₁ j₂ hle; induction hle with
    | refl => intro _ _; rfl
    | @step j hj ih =>
      intro e he
      change (if hjm : j < m then
        flipTo (seqAux M x j) (ord ⟨j, hjm⟩)
          (decide (1 - G.condEdgeProbXi ξ p q (pref j) (seqAux M x j) (ord ⟨j, hjm⟩) ≤ uVal M x ⟨j, hjm⟩))
        else seqAux M x j) e = seqAux M x j₁ e
      by_cases hjm : j < m
      · rw [dif_pos hjm]; dsimp only [flipTo]
        have hne' : e ≠ ord ⟨j, hjm⟩ := fun heq => by
          have hlt := (Finset.mem_filter.mp he).2
          rw [heq, Equiv.symm_apply_apply] at hlt
          exact (not_lt_of_ge hj) hlt
        rw [Function.update_of_ne hne']; exact ih e he
      · rw [dif_neg hjm]; exact ih e he
  -- Monotonicity of `seqAux` in the cube bits.
  have hseq_mono : ∀ (M : ℕ) (x₁ x₂ : Cube.Space (m * M)),
      (∀ i, x₁ i = true → x₂ i = true) → ∀ j : ℕ, seqAux M x₁ j ≤ seqAux M x₂ j := by
    intro M x₁ x₂ hle j; induction j with
    | zero => intro _ h; cases h
    | succ j ih =>
      change (if hjm : j < m then
        flipTo (seqAux M x₁ j) (ord ⟨j, hjm⟩)
          (decide (1 - G.condEdgeProbXi ξ p q (pref j) (seqAux M x₁ j) (ord ⟨j, hjm⟩) ≤ uVal M x₁ ⟨j, hjm⟩))
        else seqAux M x₁ j) ≤
        (if hjm : j < m then
        flipTo (seqAux M x₂ j) (ord ⟨j, hjm⟩)
          (decide (1 - G.condEdgeProbXi ξ p q (pref j) (seqAux M x₂ j) (ord ⟨j, hjm⟩) ≤ uVal M x₂ ⟨j, hjm⟩))
        else seqAux M x₂ j)
      by_cases hjm : j < m
      · rw [dif_pos hjm, dif_pos hjm]; intro e he
        by_cases heq : e = ord ⟨j, hjm⟩
        · subst heq; simp only [flipTo, Function.update_self, decide_eq_true_eq] at he ⊢
          have hp_le := G.condEdgeProbXi_mono ξ hp0 hp1 hq (pref j) (fun e' _ => ih e') (ord ⟨j, hjm⟩)
          have hu_le := huVal_mono M x₁ x₂ ⟨j, hjm⟩ hle
          linarith
        · simp only [flipTo, Function.update_of_ne heq] at he ⊢; exact ih e he
      · rw [dif_neg hjm, dif_neg hjm]; exact ih
  -- Helper: dyadic grid property of `uVal M x k`: `(2^M : ℝ) * uVal M x k` is an integer in `[0, 2^M - 1]`.
  -- Exact count of bits of `Fin M` encoding `n ∈ [0, 2^M - 1]`.
  let bitsToNat (M : ℕ) (y : Fin M → Bool) : ℕ :=
    ∑ b : Fin M, if y b = true then 2 ^ (M - 1 - b.val) else 0
  have huVal_eq_div : ∀ (M : ℕ) (x : Cube.Space (m * M)) (k : Fin m),
      uVal M x k =
      (bitsToNat M (fun b => x ⟨k.val * M + b.val, by
        have hk := k.isLt; have hb := b.isLt
        calc k.val * M + b.val < k.val * M + M := Nat.add_lt_add_left hb _
          _ = (k.val + 1) * M := by ring
          _ ≤ m * M := Nat.mul_le_mul_right M hk⟩) : ℝ) / (2 : ℝ) ^ M := by
    intro M x k; dsimp only [uVal, bitsToNat]; rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [Nat.cast_pow, Nat.cast_ofNat]
      have hsum_exp : (M - 1 - b.val) + (b.val + 1) = M := by have := b.isLt; omega
      have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ (M - 1 - b.val) * (2 : ℝ) ^ (b.val + 1) := by
        rw [← pow_add, hsum_exp]
      rw [hpow]; field_simp
    · simp
  -- Bijection `(Fin M → Bool) ≃ Fin (2^M)` via `bitsToNat`.
  have hbits_bij : ∀ (M : ℕ), ∃ e : (Fin M → Bool) ≃ Fin (2 ^ M),
      ∀ y, (e y).val = bitsToNat M y := by
    intro M
    have hinj : Function.Injective (bitsToNat M) := by
      induction M with
      | zero => intro y₁ y₂ _; funext b; exact Fin.elim0 b
      | succ M ih =>
        intro y₁ y₂ heq
        have hsplit : ∀ y : Fin (M + 1) → Bool,
            bitsToNat (M + 1) y =
              (if y ⟨0, Nat.succ_pos M⟩ = true then 2 ^ M else 0) +
              bitsToNat M (fun b => y (Fin.succ b)) := fun y => by
          dsimp only [bitsToNat]
          rw [Fin.sum_univ_succ]; congr 1
          · refine Finset.sum_congr rfl fun b _ => ?_
            have : M + 1 - 1 - (Fin.succ b).val = M - 1 - b.val := by rw [Fin.val_succ]; omega
            rw [this]
        have hlt_tail : ∀ y : Fin (M + 1) → Bool, bitsToNat M (fun b => y (Fin.succ b)) < 2 ^ M := by
          intro y
          have hbd : ∀ (k : ℕ) (z : Fin k → Bool), bitsToNat k z < 2 ^ k := by
            intro k; induction k with
            | zero => intro z; simp [bitsToNat]
            | succ k ihk =>
              intro z; dsimp only [bitsToNat]; rw [Fin.sum_univ_succ]
              have htail := ihk (fun b => z (Fin.succ b))
              have heq_t : ∑ i : Fin k, (if z (Fin.succ i) = true then 2 ^ (k + 1 - 1 - (Fin.succ i).val) else 0) =
                  bitsToNat k (fun b => z (Fin.succ b)) := by
                dsimp only [bitsToNat]; refine Finset.sum_congr rfl fun b _ => ?_
                have : k + 1 - 1 - (Fin.succ b).val = k - 1 - b.val := by rw [Fin.val_succ]; omega
                rw [this]
              rw [heq_t]; simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
              split_ifs
              · calc 2 ^ k + bitsToNat k (fun b => z (Fin.succ b)) < 2 ^ k + 2 ^ k := Nat.add_lt_add_left htail _
                  _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
              · calc 0 + bitsToNat k (fun b => z (Fin.succ b)) < 2 ^ k := by simpa using htail
                  _ ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
          exact hbd M (fun b => y (Fin.succ b))
        rw [hsplit y₁, hsplit y₂] at heq
        have ht1 := hlt_tail y₁; have ht2 := hlt_tail y₂
        have h0 : y₁ ⟨0, Nat.succ_pos M⟩ = y₂ ⟨0, Nat.succ_pos M⟩ := by
          cases h1 : y₁ ⟨0, Nat.succ_pos M⟩ <;> cases h2 : y₂ ⟨0, Nat.succ_pos M⟩
          · rfl
          · exfalso; rw [h1, h2] at heq; simp at heq; omega
          · exfalso; rw [h1, h2] at heq; simp at heq; omega
          · rfl
        have htail_eq : bitsToNat M (fun b => y₁ (Fin.succ b)) = bitsToNat M (fun b => y₂ (Fin.succ b)) := by
          rw [h0] at heq; omega
        have hrest := ih htail_eq
        funext i; refine Fin.cases ?_ (fun b => congrFun hrest b) i
        exact h0
    have hlt : ∀ (k : ℕ) (y : Fin k → Bool), bitsToNat k y < 2 ^ k := by
      intro k; induction k with
      | zero => intro _; simp [bitsToNat]
      | succ k ih =>
        intro y; dsimp only [bitsToNat]; rw [Fin.sum_univ_succ]
        have heq_t : ∑ i : Fin k, (if y (Fin.succ i) = true then 2 ^ (k + 1 - 1 - (Fin.succ i).val) else 0) =
            bitsToNat k (fun b => y (Fin.succ b)) := by
          dsimp only [bitsToNat]; refine Finset.sum_congr rfl fun b _ => ?_
          have : k + 1 - 1 - (Fin.succ b).val = k - 1 - b.val := by rw [Fin.val_succ]; omega
          rw [this]
        rw [heq_t]; have htail := ih (fun b => y (Fin.succ b))
        simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
        split_ifs
        · calc 2 ^ k + bitsToNat k (fun b => y (Fin.succ b)) < 2 ^ k + 2 ^ k := Nat.add_lt_add_left htail _
            _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
        · calc 0 + bitsToNat k (fun b => y (Fin.succ b)) < 2 ^ k := by simpa using htail
            _ ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
    let f : (Fin M → Bool) → Fin (2 ^ M) := fun y => ⟨bitsToNat M y, hlt M y⟩
    have hf_inj : Function.Injective f := fun y₁ y₂ h => hinj (congrArg Fin.val h)
    have hcard : Fintype.card (Fin M → Bool) = Fintype.card (Fin (2 ^ M)) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩), fun _ => rfl⟩
  -- For any `M ≥ 1` and threshold `t ∈ [0, 1]`, probability of `t ≤ uVal` is within `2^(-M)` of `1 - t`.
  have hbits_prob : ∀ (M : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      |((Finset.univ.filter (fun y : Fin M → Bool => t ≤ (bitsToNat M y : ℝ) / (2 : ℝ) ^ M)).card : ℝ) / (2 : ℝ) ^ M -
        (1 - t)| ≤ ((2 : ℝ) ^ M)⁻¹ := by
    intro M t ht0 ht1
    obtain ⟨eb, heb⟩ := hbits_bij M
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hlt_M : ∀ (k : ℕ) (y : Fin k → Bool), bitsToNat k y < 2 ^ k := by
      intro k; induction k with
      | zero => intro _; simp [bitsToNat]
      | succ k ih =>
        intro y; dsimp only [bitsToNat]; rw [Fin.sum_univ_succ]
        have heq_t : ∑ i : Fin k, (if y (Fin.succ i) = true then 2 ^ (k + 1 - 1 - (Fin.succ i).val) else 0) =
            bitsToNat k (fun b => y (Fin.succ b)) := by
          dsimp only [bitsToNat]; refine Finset.sum_congr rfl fun b _ => ?_
          have : k + 1 - 1 - (Fin.succ b).val = k - 1 - b.val := by rw [Fin.val_succ]; omega
          rw [this]
        rw [heq_t]; have htail := ih (fun b => y (Fin.succ b))
        simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
        split_ifs
        · calc 2 ^ k + bitsToNat k (fun b => y (Fin.succ b)) < 2 ^ k + 2 ^ k := Nat.add_lt_add_left htail _
            _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
        · calc 0 + bitsToNat k (fun b => y (Fin.succ b)) < 2 ^ k := by simpa using htail
            _ ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
    -- Also add local `tendsto` helpers right above `hlaw_tend` later.
    let c : ℕ := Nat.ceil (t * (2 : ℝ) ^ M)
    have hc_le : c ≤ 2 ^ M := by
      apply Nat.ceil_le.mpr; push_cast; nlinarith
    have hcard_eq : (Finset.univ.filter (fun y : Fin M → Bool => t ≤ (bitsToNat M y : ℝ) / (2 : ℝ) ^ M)).card =
        2 ^ M - c := by
      have hiff : ∀ y : Fin M → Bool, (t ≤ (bitsToNat M y : ℝ) / (2 : ℝ) ^ M) ↔ c ≤ (eb y).val := fun y => by
        rw [heb y, le_div_iff₀ h2pos, Nat.ceil_le]
      calc (Finset.univ.filter (fun y : Fin M → Bool => t ≤ (bitsToNat M y : ℝ) / (2 : ℝ) ^ M)).card
          = (Finset.univ.filter (fun y : Fin M → Bool => c ≤ (eb y).val)).card := by
            congr 1; ext y; simp [hiff y]
        _ = (Finset.univ.filter (fun n : Fin (2 ^ M) => c ≤ n.val)).card := by
            refine Finset.card_bij (fun y _ => eb y) (fun y hy => by simpa using hy)
              (fun _ _ _ _ h => eb.injective h)
              (fun n hn => ⟨eb.symm n, by simpa using hn, eb.apply_symm_apply n⟩)
        _ = 2 ^ M - c := by
            have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ M))))
              (fun n : Fin (2 ^ M) => c ≤ n.val)
            have hlt_c' : (Finset.univ.filter (fun n : Fin (2 ^ M) => n.val < c)).card = c := by
              calc (Finset.univ.filter (fun n : Fin (2 ^ M) => n.val < c)).card
                  = (Finset.univ : Finset (Fin c)).card :=
                    Finset.card_bij (fun n hn => (⟨n.val, (Finset.mem_filter.mp hn).2⟩ : Fin c))
                      (fun _ _ => Finset.mem_univ _)
                      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin c → ℕ) h))
                      (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hc_le⟩, by simp [i.isLt], rfl⟩)
                _ = c := Finset.card_fin c
            have hconv : Finset.univ.filter (fun n : Fin (2 ^ M) => ¬ c ≤ n.val) =
                Finset.univ.filter (fun n : Fin (2 ^ M) => n.val < c) := by ext n; simp
            rw [hconv, hlt_c', Finset.card_fin] at htot; omega
    rw [hcard_eq, Nat.cast_sub hc_le, Nat.cast_pow, Nat.cast_ofNat]
    have hc_ge : t * (2 : ℝ) ^ M ≤ (c : ℝ) := Nat.le_ceil _
    have hc_lt : (c : ℝ) < t * (2 : ℝ) ^ M + 1 := Nat.ceil_lt_add_one (mul_nonneg ht0 h2pos.le)
    rw [abs_le]; constructor <;> [skip; skip]
    · rw [le_sub_iff_add_le, show -((2 : ℝ) ^ M)⁻¹ + (1 - t) = (2 ^ M - t * 2 ^ M - 1) / 2 ^ M by field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) h2pos.le
    · rw [sub_le_iff_le_add, show ((2 : ℝ) ^ M)⁻¹ + (1 - t) = (2 ^ M - t * 2 ^ M + 1) / 2 ^ M by field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) h2pos.le
  -- Decompose `Cube.Space (m * M) ≃ (Fin m → (Fin M → Bool))`.
  let blockEquiv (M : ℕ) : Cube.Space (m * M) ≃ (Fin m → Fin M → Bool) :=
    { toFun := fun x k b => x ⟨k.val * M + b.val, by
        have hk := k.isLt; have hb := b.isLt
        calc k.val * M + b.val < k.val * M + M := Nat.add_lt_add_left hb _
          _ = (k.val + 1) * M := by ring
          _ ≤ m * M := Nat.mul_le_mul_right M hk⟩
      invFun := fun y i =>
        if hM : 0 < M then
          y ⟨i.val / M, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm m M))⟩
            ⟨i.val % M, Nat.mod_lt i.val hM⟩
        else false
      left_inv := fun x => by
        funext i
        have hM : 0 < M := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at i; exact Fin.elim0 i
        simp only [dif_pos hM]; congr 1; apply Fin.ext; dsimp only; rw [mul_comm]; exact Nat.div_add_mod i.val M
      right_inv := fun y => by
        funext k b
        have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) b.isLt
        simp only [dif_pos hM]; congr 1
        · apply Fin.ext; dsimp only; rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt b.isLt, add_zero]
        · apply Fin.ext; dsimp only; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt] }
  -- Exact sequential distribution `PM M σ` of `seqSample M`.
  let pStep (M : ℕ) (k : Fin m) (σ : Config E) : ℝ :=
    ((Finset.univ.filter (fun y : Fin M → Bool =>
      1 - G.condEdgeProbXi ξ p q (pref k.val) σ (ord k) ≤ (bitsToNat M y : ℝ) / (2 : ℝ) ^ M)).card : ℝ) /
    (2 : ℝ) ^ M
  have hpStep_mem : ∀ (M : ℕ) (k : Fin m) (σ : Config E), 0 ≤ pStep M k σ ∧ pStep M k σ ≤ 1 := fun M k σ => by
    dsimp only [pStep]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    constructor
    · positivity
    · rw [div_le_one h2]
      calc ((Finset.univ.filter _).card : ℝ) ≤ ((Finset.univ : Finset (Fin M → Bool)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = (2 : ℝ) ^ M := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hpStep_tend : ∀ (k : Fin m) (σ : Config E),
      Filter.Tendsto (fun M : ℕ => pStep M k σ) Filter.atTop
        (nhds (G.condEdgeProbXi ξ p q (pref k.val) σ (ord k))) := fun k σ => by
    have hbd := G.condEdgeProbXi_bounds ξ hp0 hp1 hq σ (hnot_mem_pref k)
    have hpk0 : 0 ≤ G.condEdgeProbXi ξ p q (pref k.val) σ (ord k) := by
      have : 0 ≤ p / (p + q * (1 - p)) := div_nonneg hp0.le (by nlinarith)
      exact this.trans hbd.1
    have hpk1 : G.condEdgeProbXi ξ p q (pref k.val) σ (ord k) ≤ 1 := hbd.2.trans hp1.le
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨M₀, fun M hM => ?_⟩
    rw [Real.dist_eq]
    have h := hbits_prob M (1 - G.condEdgeProbXi ξ p q (pref k.val) σ (ord k)) (by linarith) (by linarith)
    simp only [sub_sub_cancel] at h
    calc |pStep M k σ - G.condEdgeProbXi ξ p q (pref k.val) σ (ord k)|
        ≤ ((2 : ℝ) ^ M)⁻¹ := h
      _ = (1 / 2 : ℝ) ^ M := by rw [one_div, inv_pow]
      _ ≤ (1 / 2 : ℝ) ^ M₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hM
      _ < ε := hM₀
  -- Exact law of `seqSample M`: product of `pStep` factors.
  have hlaw_seq : ∀ (M : ℕ) (σ : Config E),
      Cube.expect (fun x : Cube.Space (m * M) => @ite ℝ (seqSample M x = σ) (Classical.propDecidable _) (1 : ℝ) 0) =
      ∏ k : Fin m, if σ (ord k) = true then pStep M k σ else 1 - pStep M k σ := by
    intro M σ
    have hgen : ∀ (j : ℕ), j ≤ m →
        Cube.expect (fun x : Cube.Space (m * M) =>
          @ite ℝ (∀ k : Fin m, k.val < j → seqAux M x j (ord k) = σ (ord k)) (Classical.propDecidable _) (1 : ℝ) 0) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin m => k.val < j),
          if σ (ord k) = true then pStep M k σ else 1 - pStep M k σ := by
      intro j hj; induction j with
      | zero =>
        simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, Finset.filter_false, Finset.prod_empty]
        have : (fun _ : Cube.Space (m * M) => if True then (1 : ℝ) else 0) = (fun _ => 1) := by
          funext _; simp
        rw [this]; exact Cube.expect_const 1
      | succ j ih =>
        have hjm : j < m := Nat.lt_of_succ_le hj
        let kj : Fin m := ⟨j, hjm⟩
        have hfilt : Finset.univ.filter (fun k : Fin m => k.val < j + 1) =
            insert kj (Finset.univ.filter (fun k : Fin m => k.val < j)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, kj]
          constructor
          · intro h; by_cases hlt : k.val < j
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext (show k.val = j by omega))
          · rintro (rfl | hlt)
            · exact Nat.lt_succ_self j
            · exact Nat.lt_succ_of_lt hlt
        rw [hfilt, Finset.prod_insert (by simp [kj]), ← ih (Nat.le_of_lt hjm)]
        -- Reindex via `blockEquiv M`, separating coordinate `kj` from the rest!
        let fPrev (y : Fin m → Fin M → Bool) : Prop :=
          ∀ k : Fin m, k.val < j → seqAux M ((blockEquiv M).symm y) j (ord k) = σ (ord k)
        have hprev_indep : ∀ (y : Fin m → Fin M → Bool) (yb : Fin M → Bool),
            seqAux M ((blockEquiv M).symm (Function.update y kj yb)) j =
            seqAux M ((blockEquiv M).symm y) j := by
          intro y yb
          have hind : ∀ t ≤ j, seqAux M ((blockEquiv M).symm (Function.update y kj yb)) t =
              seqAux M ((blockEquiv M).symm y) t := by
            intro t ht; induction t with
            | zero => rfl
            | succ t iht =>
              have htm : t < m := by omega
              rw [hseqAux_succ, hseqAux_succ, dif_pos htm, dif_pos htm, iht (Nat.le_of_lt ht)]
              have hne : (⟨t, htm⟩ : Fin m) ≠ kj := fun h => by
                have := congrArg Fin.val h; simp [kj] at this; omega
              have hu_eq : uVal M ((blockEquiv M).symm (Function.update y kj yb)) ⟨t, htm⟩ =
                  uVal M ((blockEquiv M).symm y) ⟨t, htm⟩ := by
                rw [huVal_eq_div, huVal_eq_div]; congr 1; congr 1; congr 1
                funext b
                change blockEquiv M ((blockEquiv M).symm (Function.update y kj yb)) ⟨t, htm⟩ b =
                  blockEquiv M ((blockEquiv M).symm y) ⟨t, htm⟩ b
                rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Function.update_of_ne hne]
              rw [hu_eq]
          exact hind j le_rfl
        have hpk_eq_σ : ∀ (y : Fin m → Fin M → Bool), fPrev y →
            G.condEdgeProbXi ξ p q (pref j) (seqAux M ((blockEquiv M).symm y) j) (ord kj) =
            G.condEdgeProbXi ξ p q (pref j) σ (ord kj) := fun y hy => by
          unfold condEdgeProbXi
          have hiff : ∀ ω' : Config E,
              (∀ e' ∈ pref j, ω' e' = seqAux M ((blockEquiv M).symm y) j e') ↔
              (∀ e' ∈ pref j, ω' e' = σ e') := fun ω' =>
            forall₂_congr fun e' he' => by
              have hlt : (ord.symm e').val < j := (Finset.mem_filter.mp he').2
              have := hy (ord.symm e') hlt; rw [ord.apply_symm_apply] at this; rw [this]
          simp_rw [hiff]
        unfold Cube.expect
        rw [← Equiv.sum_comp (blockEquiv M).symm]
        rw [← Equiv.sum_comp (blockEquiv M).symm]
        have hstep_y : ∀ y : Fin m → Fin M → Bool,
            ∑ yb : Fin M → Bool,
              (if ∀ k : Fin m, k.val < j + 1 →
                seqAux M ((blockEquiv M).symm (Function.update y kj yb)) (j + 1) (ord k) = σ (ord k)
              then (1 : ℝ) else 0) =
            (2 : ℝ) ^ M *
              (if σ (ord kj) = true then pStep M kj σ else 1 - pStep M kj σ) *
              (@ite ℝ (fPrev y) (Classical.propDecidable _) (1 : ℝ) 0) := fun y => by
          have hprev_y : ∀ yb : Fin M → Bool,
              (∀ k : Fin m, k.val < j + 1 →
                seqAux M ((blockEquiv M).symm (Function.update y kj yb)) (j + 1) (ord k) = σ (ord k)) ↔
              fPrev y ∧ decide (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M) = σ (ord kj) := fun yb => by
            constructor
            · intro h; refine ⟨fun k hk => ?_, ?_⟩
              · have h1 := h k (Nat.lt_succ_of_lt hk)
                have hne : ord k ≠ ord ⟨j, hjm⟩ := fun heq => by
                  have := congrArg Fin.val (ord.injective heq); change k.val = j at this; omega
                rw [hseqAux_succ, dif_pos hjm] at h1
                change Function.update (seqAux M ((blockEquiv M).symm (Function.update y kj yb)) j) (ord ⟨j, hjm⟩) _ (ord k) = σ (ord k) at h1
                rw [Function.update_of_ne hne, hprev_indep y yb] at h1; exact h1
              · have hf : fPrev y := fun k hk => by
                  have h1 := h k (Nat.lt_succ_of_lt hk)
                  have hne : ord k ≠ ord ⟨j, hjm⟩ := fun heq => by
                    have := congrArg Fin.val (ord.injective heq); change k.val = j at this; omega
                  rw [hseqAux_succ, dif_pos hjm] at h1
                  change Function.update (seqAux M ((blockEquiv M).symm (Function.update y kj yb)) j) (ord ⟨j, hjm⟩) _ (ord k) = σ (ord k) at h1
                  rw [Function.update_of_ne hne, hprev_indep y yb] at h1; exact h1
                have h1 := h kj (Nat.lt_succ_self j)
                rw [hseqAux_succ, dif_pos hjm] at h1
                change Function.update (seqAux M ((blockEquiv M).symm (Function.update y kj yb)) j) (ord kj)
                  (decide (1 - G.condEdgeProbXi ξ p q (pref j) (seqAux M ((blockEquiv M).symm (Function.update y kj yb)) j) (ord kj) ≤
                    uVal M ((blockEquiv M).symm (Function.update y kj yb)) kj)) (ord kj) = σ (ord kj) at h1
                rw [Function.update_self, hprev_indep y yb, hpk_eq_σ y hf, huVal_eq_div] at h1
                have hb_eq : (fun b => (blockEquiv M).symm (Function.update y kj yb)
                    ⟨kj.val * M + b.val, by
                      have hk := kj.isLt; have hb := b.isLt
                      calc kj.val * M + b.val < kj.val * M + M := Nat.add_lt_add_left hb _
                        _ = (kj.val + 1) * M := by ring
                        _ ≤ m * M := Nat.mul_le_mul_right M hk⟩) = yb := by
                  funext b
                  change blockEquiv M ((blockEquiv M).symm (Function.update y kj yb)) kj b = yb b
                  rw [Equiv.apply_symm_apply, Function.update_self]
                rwa [hb_eq] at h1
            · rintro ⟨hf, hd⟩ k hk
              by_cases hlt : k.val < j
              · have hne : ord k ≠ ord ⟨j, hjm⟩ := fun heq => by
                  have := congrArg Fin.val (ord.injective heq); change k.val = j at this; omega
                rw [hseqAux_succ, dif_pos hjm]
                change Function.update (seqAux M ((blockEquiv M).symm (Function.update y kj yb)) j) (ord ⟨j, hjm⟩) _ (ord k) = σ (ord k)
                rw [Function.update_of_ne hne, hprev_indep y yb]; exact hf k hlt
              · have heq : k = kj := Fin.ext (by change k.val = j; omega)
                subst heq; rw [hseqAux_succ, dif_pos hjm]
                change Function.update (seqAux M ((blockEquiv M).symm (Function.update y kj yb)) j) (ord kj)
                  (decide (1 - G.condEdgeProbXi ξ p q (pref j) (seqAux M ((blockEquiv M).symm (Function.update y kj yb)) j) (ord kj) ≤
                    uVal M ((blockEquiv M).symm (Function.update y kj yb)) kj)) (ord kj) = σ (ord kj)
                rw [Function.update_self, hprev_indep y yb, hpk_eq_σ y hf, huVal_eq_div]
                have hb_eq : (fun b => (blockEquiv M).symm (Function.update y kj yb)
                    ⟨kj.val * M + b.val, by
                      have hk := kj.isLt; have hb := b.isLt
                      calc kj.val * M + b.val < kj.val * M + M := Nat.add_lt_add_left hb _
                        _ = (kj.val + 1) * M := by ring
                        _ ≤ m * M := Nat.mul_le_mul_right M hk⟩) = yb := by
                  funext b
                  change blockEquiv M ((blockEquiv M).symm (Function.update y kj yb)) kj b = yb b
                  rw [Equiv.apply_symm_apply, Function.update_self]
                rw [hb_eq]; exact hd
          simp_rw [hprev_y]
          by_cases hf : fPrev y
          · simp only [hf, true_and, ↓reduceIte, mul_one]
            have h2ne : (2 : ℝ) ^ M ≠ 0 := by positivity
            cases hσj : σ (ord kj)
            · simp only [Bool.false_eq_true, ↓reduceIte, pStep, kj]
              have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M → Bool)))
                (fun yb : Fin M → Bool => 1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                  (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M)
              have hsum_f : (∑ yb : Fin M → Bool,
                  if decide (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                    (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M) = false then (1 : ℝ) else 0) =
                  ((Finset.univ.filter (fun yb : Fin M → Bool =>
                    ¬ (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                      (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M))).card : ℝ) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                exact congrArg (fun s : Finset (Fin M → Bool) => (s.card : ℝ)) (by ext yb; simp)
              rw [hsum_f]
              have htot : ((Finset.univ : Finset (Fin M → Bool)).card : ℝ) = (2 : ℝ) ^ M := by
                rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
              have hcast : ((Finset.univ.filter (fun yb : Fin M → Bool =>
                    1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                      (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M)).card : ℝ) +
                  ((Finset.univ.filter (fun yb : Fin M → Bool =>
                    ¬ (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                      (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M))).card : ℝ) = (2 : ℝ) ^ M := by
                rw [← Nat.cast_add, hcard, ← htot]
              have hmul_sub : (2 : ℝ) ^ M * (1 - ((Finset.univ.filter (fun yb : Fin M → Bool =>
                    1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                      (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M)).card : ℝ) / (2 : ℝ) ^ M) =
                  ((Finset.univ.filter (fun yb : Fin M → Bool =>
                    ¬ (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                      (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M))).card : ℝ) := by
                rw [mul_sub, mul_one, mul_div_cancel₀ _ h2ne]; linarith [hcast]
              rw [hmul_sub]
            · simp only [↓reduceIte, pStep, kj]
              have hsum_t : (∑ yb : Fin M → Bool,
                  if decide (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                    (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M) = true then (1 : ℝ) else 0) =
                  ((Finset.univ.filter (fun yb : Fin M → Bool =>
                    1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                      (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M)).card : ℝ) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                exact congrArg (fun s : Finset (Fin M → Bool) => (s.card : ℝ)) (by ext yb; simp)
              rw [hsum_t, mul_div_cancel₀ _ h2ne]
          · simp [hf]
        -- Average over `yb` using independence of block `kj`.
        have hsum_avg : ∀ (h : (Fin m → Fin M → Bool) → ℝ),
            (∑ y : Fin m → Fin M → Bool, h y) =
            (∑ y : Fin m → Fin M → Bool, ∑ yb : Fin M → Bool, h (Function.update y kj yb)) / (2 : ℝ) ^ M := by
          intro h
          have heq_f : ∀ yb₀ : Fin M → Bool,
              (∑ y : Fin m → Fin M → Bool, h (Function.update y kj yb₀)) =
              (2 : ℝ) ^ M * ∑ y : Fin m → Fin M → Bool, if y kj = yb₀ then h y else 0 := fun yb₀ => by
            let e_split : (Fin m → Fin M → Bool) ≃ (Fin M → Bool) × ({k : Fin m // k ≠ kj} → Fin M → Bool) :=
              { toFun := fun y => (y kj, fun k => y k.1)
                invFun := fun p k => if hk : k = kj then p.1 else p.2 ⟨k, hk⟩
                left_inv := fun y => by
                  funext k; by_cases hk : k = kj
                  · subst hk; simp
                  · simp [hk]
                right_inv := fun ⟨a, b⟩ => by
                  ext1
                  · simp
                  · funext ⟨k, hk⟩; simp [hk] }
            rw [← Equiv.sum_comp e_split.symm, Fintype.sum_prod_type]
            rw [← Equiv.sum_comp e_split.symm, Fintype.sum_prod_type]
            have hL : ∑ a : Fin M → Bool, ∑ b, h (Function.update (e_split.symm (a, b)) kj yb₀) =
                (2 : ℝ) ^ M * ∑ b, h (e_split.symm (yb₀, b)) := by
              have hup : ∀ a b, Function.update (e_split.symm (a, b)) kj yb₀ = e_split.symm (yb₀, b) := by
                intro a b; funext k; by_cases hk : k = kj <;> simp [hk, e_split]
              simp_rw [hup, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            have hR : ∑ a : Fin M → Bool, ∑ b, (if e_split.symm (a, b) kj = yb₀ then h (e_split.symm (a, b)) else 0) =
                ∑ b, h (e_split.symm (yb₀, b)) := by
              have : ∀ a b, (if e_split.symm (a, b) kj = yb₀ then h (e_split.symm (a, b)) else 0) =
                  if a = yb₀ then h (e_split.symm (a, b)) else 0 := fun a b => by simp [e_split]
              simp_rw [this]
              rw [Finset.sum_eq_single yb₀ (fun a _ hne => Finset.sum_eq_zero fun b _ => by simp [hne]) (by simp)]
              simp
            rw [hL, hR]
          rw [Finset.sum_comm]; simp_rw [heq_f, ← Finset.mul_sum]; rw [Finset.sum_comm]
          have hsum_all : ∑ y : Fin m → Fin M → Bool, ∑ yb₀ : Fin M → Bool, (if y kj = yb₀ then h y else 0) =
              ∑ y : Fin m → Fin M → Bool, h y :=
            Finset.sum_congr rfl fun y _ => by
              rw [Finset.sum_eq_single (y kj) (fun yb _ hne => by simp [hne.symm]) (by simp)]
              simp
          rw [hsum_all]
          have h2ne : (2 : ℝ) ^ M ≠ 0 := by positivity
          field_simp
        rw [hsum_avg]
        trans (∑ y : Fin m → Fin M → Bool, (2 : ℝ) ^ M *
              (if σ (ord kj) = true then pStep M kj σ else 1 - pStep M kj σ) *
              (@ite ℝ (fPrev y) (Classical.propDecidable _) (1 : ℝ) 0)) / (2 : ℝ) ^ M / (2 : ℝ) ^ (m * M)
        · exact congrArg (fun x => x / (2 : ℝ) ^ M / (2 : ℝ) ^ (m * M))
            (Finset.sum_congr rfl fun y _ => by
              refine (Finset.sum_congr rfl fun yb _ => ?_).trans (hstep_y y)
              exact by congr 1)
        · rw [← Finset.mul_sum]
          have h2ne : (2 : ℝ) ^ M ≠ 0 := by positivity
          field_simp; ring
    have hfin := hgen m le_rfl
    have hcond_eq : ∀ x : Cube.Space (m * M),
        (∀ k : Fin m, k.val < m → seqAux M x m (ord k) = σ (ord k)) ↔ seqSample M x = σ := fun x =>
      ⟨fun h => funext fun e => by have := h (ord.symm e) (ord.symm e).isLt; rwa [ord.apply_symm_apply] at this,
       fun h k _ => by dsimp only [seqSample] at h; rw [h]⟩
    have hfilt_univ : Finset.univ.filter (fun k : Fin m => k.val < m) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ => k.isLt
    rw [hfilt_univ] at hfin
    convert hfin using 2
    funext x; congr 1; exact propext (hcond_eq x).symm
  -- Chain rule for exact FK probability: `fkProb ξ p q σ = ∏ k, condEdgeProb`!
  have hlaw_exact : ∀ (σ : Config E),
      G.fkProb ξ p q σ =
      ∏ k : Fin m, if σ (ord k) = true then G.condEdgeProbXi ξ p q (pref k.val) σ (ord k)
        else 1 - G.condEdgeProbXi ξ p q (pref k.val) σ (ord k) := by
    intro σ
    have hgen : ∀ (j : ℕ), j ≤ m →
        G.fkEventProb ξ p q (fun ω => ∀ k : Fin m, k.val < j → ω (ord k) = σ (ord k)) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin m => k.val < j),
          if σ (ord k) = true then G.condEdgeProbXi ξ p q (pref k.val) σ (ord k)
          else 1 - G.condEdgeProbXi ξ p q (pref k.val) σ (ord k) := by
      intro j hj; induction j with
      | zero =>
        simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, Finset.filter_false, Finset.prod_empty]
        rw [show (fun ω : Config E => True) = (fun _ => True) from rfl]
        have heq1 : G.fkEventProb ξ p q (fun _ => True) = ∑ ω : Config E, G.fkProb ξ p q ω := by
          unfold fkEventProb; exact Finset.sum_congr rfl fun ω _ => by simp
        rw [heq1]; exact G.sum_fkProb_eq_one ξ hp0.le hp1.le hq0
      | succ j ih =>
        have hjm : j < m := Nat.lt_of_succ_le hj
        let kj : Fin m := ⟨j, hjm⟩
        have hfilt : Finset.univ.filter (fun k : Fin m => k.val < j + 1) =
            insert kj (Finset.univ.filter (fun k : Fin m => k.val < j)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, kj]
          constructor
          · intro h; by_cases hlt : k.val < j
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext (show k.val = j by omega))
          · rintro (rfl | hlt)
            · exact Nat.lt_succ_self j
            · exact Nat.lt_succ_of_lt hlt
        rw [hfilt, Finset.prod_insert (by simp [kj]), ← ih (Nat.le_of_lt hjm)]
        have hiff_j : ∀ ω : Config E, (∀ k : Fin m, k.val < j → ω (ord k) = σ (ord k)) ↔
            (∀ e' ∈ pref j, ω e' = σ e') := fun ω =>
          ⟨fun h e' he' => by have := h (ord.symm e') (Finset.mem_filter.mp he').2; rwa [ord.apply_symm_apply] at this,
           fun h k hk => h (ord k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩)⟩
        have hiff_j1 : ∀ ω : Config E, (∀ k : Fin m, k.val < j + 1 → ω (ord k) = σ (ord k)) ↔
            (∀ e' ∈ pref j, ω e' = σ e') ∧ ω (ord kj) = σ (ord kj) := fun ω => by
          constructor
          · intro h; exact ⟨(hiff_j ω).mp fun k hk => h k (Nat.lt_succ_of_lt hk), h kj (Nat.lt_succ_self j)⟩
          · rintro ⟨h1, h2⟩ k hk
            by_cases hlt : k.val < j
            · exact (hiff_j ω).mpr h1 k hlt
            · have heq : k = kj := Fin.ext (by change k.val = j; omega); subst heq; exact h2
        unfold fkEventProb fkProb
        have hZ_pos : 0 < G.fkZ ξ p q := G.fkZ_pos ξ hp0 hp1 hq0
        have hZj_pos := G.condEdgeZ_pos ξ hp0 hp1 hq0 (pref j) σ
        have hP_j : (∑ ω : Config E, if ∀ k : Fin m, k.val < j → ω (ord k) = σ (ord k) then
              G.fkWeight ξ p q ω / G.fkZ ξ p q else 0) =
            (∑ ω : Config E, if ∀ e' ∈ pref j, ω e' = σ e' then G.fkWeight ξ p q ω else 0) / G.fkZ ξ p q := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ω _ => ?_
          simp only [hiff_j ω]; split_ifs <;> ring
        have hP_j1 : (∑ ω : Config E, if ∀ k : Fin m, k.val < j + 1 → ω (ord k) = σ (ord k) then
              G.fkWeight ξ p q ω / G.fkZ ξ p q else 0) =
            (∑ ω : Config E, if (∀ e' ∈ pref j, ω e' = σ e') ∧ ω (ord kj) = σ (ord kj) then
              G.fkWeight ξ p q ω else 0) / G.fkZ ξ p q := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ω _ => ?_
          simp only [hiff_j1 ω]; split_ifs <;> ring
        dsimp only
        have hgoal_L : (∑ ω : Config E, @ite ℝ (∀ k : Fin m, k.val < j + 1 → ω (ord k) = σ (ord k))
              (Classical.propDecidable _) (G.fkWeight ξ p q ω / G.fkZ ξ p q) 0) =
            (∑ ω : Config E, if (∀ e' ∈ pref j, ω e' = σ e') ∧ ω (ord kj) = σ (ord kj) then
              G.fkWeight ξ p q ω else 0) / G.fkZ ξ p q := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h : (∀ e' ∈ pref j, ω e' = σ e') ∧ ω (ord kj) = σ (ord kj)
          · rw [if_pos ((hiff_j1 ω).mpr h), if_pos h]
          · rw [if_neg (mt (hiff_j1 ω).mp h), if_neg h, zero_div]
        have hgoal_R : (∑ ω : Config E, @ite ℝ (∀ k : Fin m, k.val < j → ω (ord k) = σ (ord k))
              (Classical.propDecidable _) (G.fkWeight ξ p q ω / G.fkZ ξ p q) 0) =
            (∑ ω : Config E, if ∀ e' ∈ pref j, ω e' = σ e' then
              G.fkWeight ξ p q ω else 0) / G.fkZ ξ p q := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h : ∀ e' ∈ pref j, ω e' = σ e'
          · rw [if_pos ((hiff_j ω).mpr h), if_pos h]
          · rw [if_neg (mt (hiff_j ω).mp h), if_neg h, zero_div]
        trans (∑ ω : Config E, if (∀ e' ∈ pref j, ω e' = σ e') ∧ ω (ord kj) = σ (ord kj) then
            G.fkWeight ξ p q ω else 0) / G.fkZ ξ p q
        · rw [← hgoal_L]
        refine Eq.trans ?_ (congrArg _ (by convert hgoal_R.symm using 2))
        unfold condEdgeProbXi
        have hZj_ne : (∑ ω : Config E, if ∀ e' ∈ pref j, ω e' = σ e' then G.fkWeight ξ p q ω else 0) ≠ 0 := hZj_pos.ne'
        cases hσj : σ (ord kj)
        · have hsub : (∑ ω : Config E, if (∀ e' ∈ pref j, ω e' = σ e') ∧ ω (ord kj) = false then
                G.fkWeight ξ p q ω else 0) =
              (∑ ω : Config E, if ∀ e' ∈ pref j, ω e' = σ e' then G.fkWeight ξ p q ω else 0) -
              (∑ ω : Config E, if (∀ e' ∈ pref j, ω e' = σ e') ∧ ω (ord kj) = true then
                G.fkWeight ξ p q ω else 0) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases hm : ∀ e' ∈ pref j, ω e' = σ e'
            · cases hωj : ω (ord kj) <;> simp [hm, hωj]
            · simp [hm]
          simp only [Bool.false_eq_true, ↓reduceIte, hsub, kj]
          field_simp [hZj_ne, hZ_pos.ne']
        · simp only [↓reduceIte, kj]
          field_simp [hZj_ne, hZ_pos.ne']
    have hfin := hgen m le_rfl
    have hfilt_univ : Finset.univ.filter (fun k : Fin m => k.val < m) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ => k.isLt
    rw [hfilt_univ] at hfin
    rw [← hfin]; unfold fkEventProb
    rw [Finset.sum_eq_single σ]
    · simp
    · intro ω _ hne; rw [if_neg]; intro hall; apply hne; funext e
      have := hall (ord.symm e) (ord.symm e).isLt; rwa [ord.apply_symm_apply] at this
    · simp
  -- Convergence of `seqSample M`'s law to `fkProb ξ p q` as `M → ∞`!
  have hlaw_tend : ∀ σ : Config E,
      Filter.Tendsto (fun M : ℕ =>
        Cube.expect (fun x : Cube.Space (m * M) => @ite ℝ (seqSample M x = σ) (Classical.propDecidable _) (1 : ℝ) 0))
        Filter.atTop (nhds (G.fkProb ξ p q σ)) := fun σ => by
    rw [show (fun M : ℕ => Cube.expect (fun x : Cube.Space (m * M) =>
          @ite ℝ (seqSample M x = σ) (Classical.propDecidable _) (1 : ℝ) 0)) =
        (fun M : ℕ => ∏ k : Fin m, if σ (ord k) = true then pStep M k σ else 1 - pStep M k σ) from
      funext fun M => hlaw_seq M σ]
    rw [hlaw_exact σ]
    refine tendsto_prod_local (Finset.univ : Finset (Fin m)) _ _ fun k _ => ?_
    by_cases h : σ (ord k) = true
    · simp_rw [if_pos h]; exact hpStep_tend k σ
    · simp_rw [if_neg h]; exact tendsto_const_nhds.sub (hpStep_tend k σ)
  -- Apply `Cube.talagrand_cube` to `g_M := A ∘ seqSample M` for every `M ≥ 1`!
  let gM (M : ℕ) : Cube.Space (m * M) → Bool := fun x => A (seqSample M x)
  -- Variance of `gM M` converges to `fkVar ξ p q fA`.
  have hmean_tend : Filter.Tendsto (fun M : ℕ => Cube.expect (fun x => if gM M x = true then (1 : ℝ) else 0))
      Filter.atTop (nhds (G.fkExpect ξ p q fA)) := by
    have heqM : ∀ M, Cube.expect (fun x => if gM M x = true then (1 : ℝ) else 0) =
        ∑ σ : Config E, (if A σ = true then (1 : ℝ) else 0) *
          Cube.expect (fun x => @ite ℝ (seqSample M x = σ) (Classical.propDecidable _) (1 : ℝ) 0) := fun M => by
      unfold Cube.expect
      rw [show (∑ σ : Config E, (if A σ = true then (1 : ℝ) else 0) *
            ((∑ x : Cube.Space (m * M), @ite ℝ (seqSample M x = σ) (Classical.propDecidable _) (1 : ℝ) 0) / (2 : ℝ) ^ (m * M))) =
          ∑ σ : Config E, (∑ x : Cube.Space (m * M), (if A σ = true then (1 : ℝ) else 0) *
            @ite ℝ (seqSample M x = σ) (Classical.propDecidable _) (1 : ℝ) 0) / (2 : ℝ) ^ (m * M) from
        Finset.sum_congr rfl fun σ _ => by rw [← mul_div_assoc, Finset.mul_sum]]
      rw [← Finset.sum_div]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (seqSample M x) (fun σ _ hne => by rw [if_neg (Ne.symm hne), mul_zero]) (by simp)]
      rw [if_pos rfl, mul_one]
    have heqE : G.fkExpect ξ p q fA =
        ∑ σ : Config E, (if A σ = true then (1 : ℝ) else 0) * G.fkProb ξ p q σ := by
      unfold fkExpect; exact Finset.sum_congr rfl fun σ _ => by dsimp only [fA]; ring
    rw [show (fun M : ℕ => Cube.expect (fun x => if gM M x = true then (1 : ℝ) else 0)) =
        (fun M : ℕ => ∑ σ : Config E, (if A σ = true then (1 : ℝ) else 0) *
          Cube.expect (fun x => @ite ℝ (seqSample M x = σ) (Classical.propDecidable _) (1 : ℝ) 0)) from
      funext heqM]
    rw [heqE]
    refine tendsto_sum_local (Finset.univ : Finset (Config E)) _ _ fun σ _ =>
      (hlaw_tend σ).const_mul (if A σ = true then (1 : ℝ) else 0)
  have hvar_tend : Filter.Tendsto (fun M : ℕ =>
      Cube.expect (fun x => if gM M x = true then (1 : ℝ) else 0) *
      (1 - Cube.expect (fun x => if gM M x = true then (1 : ℝ) else 0)))
      Filter.atTop (nhds (G.fkVar ξ p q fA)) := by
    have hvar_eq : G.fkVar ξ p q fA = G.fkExpect ξ p q fA * (1 - G.fkExpect ξ p q fA) := by
      unfold fkVar fkCov
      have hsq : G.fkExpect ξ p q (fun ω => fA ω * fA ω) = G.fkExpect ξ p q fA := by
        unfold fkExpect; exact Finset.sum_congr rfl fun ω _ => by dsimp only [fA]; split_ifs <;> ring
      rw [hsq]; ring
    rw [hvar_eq]
    exact Filter.Tendsto.mul hmean_tend (Filter.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ))) hmean_tend)
  -- Helper: forced sequential sampler `forceAux M k c x j` runs `seqAux` but forces step `k` to `c`.
  let forceAux (M : ℕ) (k : Fin m) (c : Bool) (x : Cube.Space (m * M)) : ℕ → Config E :=
    Nat.rec (fun _ => false) fun j prev =>
      if hj : j < m then
        let kj : Fin m := ⟨j, hj⟩
        let pk := G.condEdgeProbXi ξ p q (pref j) prev (ord kj)
        let bit := if kj = k then c else decide (1 - pk ≤ uVal M x kj)
        flipTo prev (ord kj) bit
      else prev
  have hforceAux_succ : ∀ (M : ℕ) (k : Fin m) (c : Bool) (x : Cube.Space (m * M)) (j : ℕ),
      forceAux M k c x (j + 1) =
        if hj : j < m then
          flipTo (forceAux M k c x j) (ord ⟨j, hj⟩)
            (if (⟨j, hj⟩ : Fin m) = k then c
             else decide (1 - G.condEdgeProbXi ξ p q (pref j) (forceAux M k c x j) (ord ⟨j, hj⟩) ≤ uVal M x ⟨j, hj⟩))
        else forceAux M k c x j := fun _ _ _ _ _ => rfl
  let forceSample (M : ℕ) (k : Fin m) (c : Bool) (x : Cube.Space (m * M)) : Config E :=
    forceAux M k c x m
  -- Exact bound on `bitsToNat` crossing threshold `t` when flipping bit `b`.
  have hbits_cross : ∀ (M : ℕ) (b : Fin M) (t : ℝ),
      ((Finset.univ.filter (fun y : Fin M → Bool =>
        (bitsToNat M (Function.update y b false) : ℝ) / (2 : ℝ) ^ M < t ∧
        t ≤ (bitsToNat M (Function.update y b true) : ℝ) / (2 : ℝ) ^ M)).card : ℝ) / (2 : ℝ) ^ M ≤
      ((2 : ℝ) ^ b.val)⁻¹ := by
    intro M b t
    obtain ⟨eb, heb⟩ := hbits_bij M
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    let step : ℕ := 2 ^ (M - 1 - b.val)
    have hstep_eq : ∀ y : Fin M → Bool,
        bitsToNat M (Function.update y b true) = bitsToNat M (Function.update y b false) + step := fun y => by
      dsimp only [bitsToNat, step]
      have hs : ∀ (c : Bool),
          ∑ b' : Fin M, (if Function.update y b c b' = true then 2 ^ (M - 1 - b'.val) else 0) =
          (if c = true then 2 ^ (M - 1 - b.val) else 0) +
          ∑ b' ∈ Finset.univ.erase b, if y b' = true then 2 ^ (M - 1 - b'.val) else 0 := fun c => by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun b' hb' => ?_
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hb')]
      rw [hs true, hs false]; simp; omega
    -- Count `y` with `y b = false` in the crossing set: at most `step`.
    let S := Finset.univ.filter (fun y : Fin M → Bool =>
      (bitsToNat M (Function.update y b false) : ℝ) / (2 : ℝ) ^ M < t ∧
      t ≤ (bitsToNat M (Function.update y b true) : ℝ) / (2 : ℝ) ^ M)
    let S0 := S.filter (fun y => y b = false)
    have hS_eq : S.card = 2 * S0.card := by
      let S1 := S.filter (fun y => y b = true)
      have hpart : S = S0 ∪ S1 := by
        ext y; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]; constructor
        · intro hy; cases hb' : y b
          · exact Or.inl ⟨hy, rfl⟩
          · exact Or.inr ⟨hy, rfl⟩
        · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
      have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0] at h1; cases h1
      have hbij : S0.card = S1.card := Finset.card_bij (fun y _ => Function.update y b true)
        (fun y hy => by
          have ⟨hyS, _⟩ := Finset.mem_filter.mp hy
          have ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hyS).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
          · simpa [Function.update_idem] using hlo
          · simpa [Function.update_idem] using hhi)
        (fun y₁ hy₁ y₂ hy₂ heq => by
          have h1 := (Finset.mem_filter.mp hy₁).2
          have h2 := (Finset.mem_filter.mp hy₂).2
          funext b'; by_cases hbb : b' = b
          · subst hbb; rw [h1, h2]
          · have := congrFun heq b'; simpa [Function.update_of_ne hbb] using this)
        (fun y hy => by
          have ⟨hyS, hy1⟩ := Finset.mem_filter.mp hy
          have ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hyS).2
          refine ⟨Function.update y b false, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩,
            by funext b'; by_cases hbb : b' = b <;> simp [hbb, hy1]⟩
          · simpa [Function.update_idem] using hlo
          · simpa [Function.update_idem] using hhi)
      rw [hpart, Finset.card_union_of_disjoint hdisj, ← hbij]; omega
    have hS0_le : S0.card ≤ step := by
      let lo : ℤ := Int.ceil (t * (2 : ℝ) ^ M) - step
      -- Map `S0` injectively into `Finset.Ico lo (lo + step)`.
      have hmap : S0.card ≤ (Finset.Ico lo (lo + (step : ℤ))).card := by
        refine Finset.card_le_card_of_injOn (fun y => (bitsToNat M y : ℤ)) ?_ ?_
        · intro y hy
          have ⟨hyS, hy0⟩ := Finset.mem_filter.mp hy
          have ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hyS).2
          have hup0 : Function.update y b false = y := by
            funext b'; by_cases h : b' = b <;> simp [h, hy0]
          rw [hup0] at hlo
          rw [hstep_eq y, hup0] at hhi
          have hlt_R : (bitsToNat M y : ℝ) < t * (2 : ℝ) ^ M := (div_lt_iff₀ h2pos).mp hlo
          have hge_R : t * (2 : ℝ) ^ M ≤ (bitsToNat M y : ℝ) + (step : ℝ) := by
            have := (le_div_iff₀ h2pos).mp hhi; push_cast at this; linarith
          have hlt_ceil : (bitsToNat M y : ℤ) < Int.ceil (t * (2 : ℝ) ^ M) := by
            by_contra hge; push_neg at hge
            have : t * (2 : ℝ) ^ M ≤ (Int.ceil (t * (2 : ℝ) ^ M) : ℝ) := Int.le_ceil _
            have : (Int.ceil (t * (2 : ℝ) ^ M) : ℝ) ≤ (bitsToNat M y : ℝ) := by exact_mod_cast hge
            linarith
          have hge_ceil : Int.ceil (t * (2 : ℝ) ^ M) ≤ (bitsToNat M y : ℤ) + (step : ℤ) := by
            rw [Int.ceil_le]; exact_mod_cast hge_R
          rw [Finset.mem_coe, Finset.mem_Ico]; dsimp only [lo]; constructor <;> omega
        · intro y₁ _ y₂ _ heq
          have : bitsToNat M y₁ = bitsToNat M y₂ := Int.ofNat.inj heq
          exact eb.injective (Fin.ext (by rw [heb y₁, heb y₂, this]))
      calc S0.card ≤ (Finset.Ico lo (lo + (step : ℤ))).card := hmap
        _ = step := by rw [Int.card_Ico]; simp
    have hcard_le : (S.card : ℝ) ≤ (2 : ℝ) ^ (M - b.val) := by
      have hnat : S.card ≤ 2 ^ (M - b.val) := by
        rw [hS_eq]; calc 2 * S0.card ≤ 2 * step := Nat.mul_le_mul_left 2 hS0_le
          _ = 2 ^ (M - b.val) := by
              dsimp only [step]; rw [← pow_succ']
              congr 1; have := b.isLt; omega
      exact_mod_cast hnat
    calc (S.card : ℝ) / (2 : ℝ) ^ M
        ≤ (2 : ℝ) ^ (M - b.val) / (2 : ℝ) ^ M := div_le_div_of_nonneg_right hcard_le h2pos.le
      _ = ((2 : ℝ) ^ b.val)⁻¹ := by
          have hsum : (M - b.val) + b.val = M := by have := b.isLt; omega
          have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ (M - b.val) * (2 : ℝ) ^ b.val := by
            rw [← pow_add, hsum]
          rw [hpow]; field_simp
  -- For `M ≥ 1`, let `PF M k := P_M(A(forceSample M k true) ≠ A(forceSample M k false))`.
  let PF (M : ℕ) (k : Fin m) : ℝ :=
    Cube.expect (fun x : Cube.Space (m * M) =>
      if A (forceSample M k false x) ≠ A (forceSample M k true x) then (1 : ℝ) else 0)
  -- `PF M k = 0` for `k ≥ r`!
  have hPF_zero : ∀ (M : ℕ) (k : Fin m), r ≤ k.val → PF M k = 0 := fun M k hkr => by
    dsimp only [PF]; unfold Cube.expect
    have hlt_eq : ∀ (x : Cube.Space (m * M)) (j : ℕ), j ≤ k.val →
        forceAux M k false x j = forceAux M k true x j := by
      intro x j hjk; induction j with
      | zero => rfl
      | succ j ih =>
        have hjm : j < m := lt_of_lt_of_le hjk (Nat.le_of_lt k.isLt)
        rw [hforceAux_succ, hforceAux_succ, dif_pos hjm, dif_pos hjm, ih (Nat.le_of_lt hjk)]
        have hne : (⟨j, hjm⟩ : Fin m) ≠ k := fun h => by
          have := congrArg Fin.val h; change j = k.val at this; omega
        rw [if_neg hne, if_neg hne]
    have hpref_inv : ∀ (c : Bool) (x : Cube.Space (m * M)) (j₁ j₂ : ℕ), j₁ ≤ j₂ →
        ∀ e ∈ pref j₁, forceAux M k c x j₂ e = forceAux M k c x j₁ e := by
      intro c x j₁ j₂ hle; induction hle with
      | refl => intro _ _; rfl
      | @step j hj ih =>
        intro e he; rw [hforceAux_succ]
        by_cases hjm : j < m
        · rw [dif_pos hjm]; dsimp only [flipTo]
          have hne : e ≠ ord ⟨j, hjm⟩ := fun heq => by
            have hlt := (Finset.mem_filter.mp he).2
            rw [heq, Equiv.symm_apply_apply] at hlt
            exact (not_lt_of_ge hj) hlt
          rw [Function.update_of_ne hne]; exact ih e he
        · rw [dif_neg hjm]; exact ih e he
    have hA_eq : ∀ x : Cube.Space (m * M), A (forceSample M k false x) = A (forceSample M k true x) := fun x =>
      hA_pref _ _ fun i hi => by
        have hmem : ord i ∈ pref k.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using lt_of_lt_of_le hi hkr⟩
        dsimp only [forceSample]
        rw [hpref_inv false x k.val m (Nat.le_of_lt k.isLt) (ord i) hmem,
            hpref_inv true x k.val m (Nat.le_of_lt k.isLt) (ord i) hmem,
            hlt_eq x k.val le_rfl]
    simp [hA_eq]
  -- `forceSample M k c x` does NOT depend on block `k` of `x`.
  have hforce_indep : ∀ (M : ℕ) (k : Fin m) (c : Bool) (y : Fin m → Fin M → Bool) (yb : Fin M → Bool) (j : ℕ),
      forceAux M k c ((blockEquiv M).symm (Function.update y k yb)) j =
      forceAux M k c ((blockEquiv M).symm y) j := by
    intro M k c y yb j; induction j with
    | zero => rfl
    | succ j ih =>
      rw [hforceAux_succ, hforceAux_succ]; by_cases hjm : j < m
      · rw [dif_pos hjm, dif_pos hjm, ih]
        by_cases heq : (⟨j, hjm⟩ : Fin m) = k
        · rw [if_pos heq, if_pos heq]
        · rw [if_neg heq, if_neg heq]
          have hu_eq : uVal M ((blockEquiv M).symm (Function.update y k yb)) ⟨j, hjm⟩ =
              uVal M ((blockEquiv M).symm y) ⟨j, hjm⟩ := by
            rw [huVal_eq_div, huVal_eq_div]; congr 1; congr 1; congr 1; funext b
            change blockEquiv M ((blockEquiv M).symm (Function.update y k yb)) ⟨j, hjm⟩ b =
              blockEquiv M ((blockEquiv M).symm y) ⟨j, hjm⟩ b
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Function.update_of_ne heq]
          rw [hu_eq]
      · rw [dif_neg hjm, dif_neg hjm, ih]
  -- If `seqSample M x` has edge `ord k = c`, then `seqSample M x = forceSample M k c x`.
  have hseq_eq_force : ∀ (M : ℕ) (x : Cube.Space (m * M)) (k : Fin m) (c : Bool),
      seqAux M x (k.val + 1) (ord k) = c → seqSample M x = forceSample M k c x := by
    intro M x k c hkc
    have hind : ∀ j : ℕ, seqAux M x j = forceAux M k c x j := by
      intro j; induction j with
      | zero => rfl
      | succ j ih =>
        rw [hseqAux_succ, hforceAux_succ]; by_cases hjm : j < m
        · rw [dif_pos hjm, dif_pos hjm, ih]
          by_cases heq : (⟨j, hjm⟩ : Fin m) = k
          · rw [if_pos heq]
            have hval := hkc; rw [hseqAux_succ, dif_pos k.isLt] at hval
            simp only [flipTo, Function.update_self] at hval
            have heqj : j = k.val := congrArg Fin.val heq
            have hval' : decide (1 - G.condEdgeProbXi ξ p q (pref j) (seqAux M x j) (ord ⟨j, hjm⟩) ≤ uVal M x ⟨j, hjm⟩) = c := by
              subst heqj; exact hval
            rw [← ih, hval']
          · rw [if_neg heq]
        · rw [dif_neg hjm, dif_neg hjm, ih]
    exact hind m
  -- Exact monotonicity: `forceSample M k false x ≤ seqSample M x ≤ forceSample M k true x`.
  have hforce_sand : ∀ (M : ℕ) (x : Cube.Space (m * M)) (k : Fin m),
      forceSample M k false x ≤ seqSample M x ∧ seqSample M x ≤ forceSample M k true x := by
    intro M x k
    have hind : ∀ j : ℕ, forceAux M k false x j ≤ seqAux M x j ∧ seqAux M x j ≤ forceAux M k true x j := by
      intro j; induction j with
      | zero => exact And.intro (fun _ h => by cases h) (fun _ h => by cases h)
      | succ j ih =>
        rw [hseqAux_succ, hforceAux_succ, hforceAux_succ]; by_cases hjm : j < m
        · rw [dif_pos hjm, dif_pos hjm, dif_pos hjm]
          have hpk_lo := G.condEdgeProbXi_mono ξ hp0 hp1 hq (pref j) (fun e' _ => ih.1 e') (ord ⟨j, hjm⟩)
          have hpk_hi := G.condEdgeProbXi_mono ξ hp0 hp1 hq (pref j) (fun e' _ => ih.2 e') (ord ⟨j, hjm⟩)
          constructor <;> intro e he
          · by_cases heq : e = ord ⟨j, hjm⟩
            · subst heq; simp only [flipTo, Function.update_self] at he ⊢
              by_cases hkj : (⟨j, hjm⟩ : Fin m) = k
              · rw [if_pos hkj] at he; cases he
              · rw [if_neg hkj] at he; simp only [decide_eq_true_eq] at he ⊢; linarith
            · simp only [flipTo, Function.update_of_ne heq] at he ⊢; exact ih.1 e he
          · by_cases heq : e = ord ⟨j, hjm⟩
            · subst heq; simp only [flipTo, Function.update_self] at he ⊢
              by_cases hkj : (⟨j, hjm⟩ : Fin m) = k
              · rw [if_pos hkj]
              · rw [if_neg hkj]; simp only [decide_eq_true_eq] at he ⊢; linarith
            · simp only [flipTo, Function.update_of_ne heq] at he ⊢; exact ih.2 e he
        · rw [dif_neg hjm, dif_neg hjm, dif_neg hjm]; exact ih
    exact hind m
  -- Bit-flip influence bound: `influence (k*M + b) (gM M) ≤ 2^(-b) * PF M k` for every `M ≥ 1`.
  have hinf_bound : ∀ (M : ℕ) (hM : 0 < M) (i : Fin (m * M)),
      let k : Fin m := ⟨i.val / M, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm m M))⟩
      let b : Fin M := ⟨i.val % M, Nat.mod_lt i.val hM⟩
      Cube.influence i (gM M) ≤ ((2 : ℝ) ^ b.val)⁻¹ * PF M k := by
    intro M hM i; dsimp only
    set k : Fin m := ⟨i.val / M, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm m M))⟩
    set b : Fin M := ⟨i.val % M, Nat.mod_lt i.val hM⟩
    have hi_eq : k.val * M + b.val = i.val := by
      change i.val / M * M + i.val % M = i.val; rw [mul_comm]; exact Nat.div_add_mod i.val M
    have hset_eq : ∀ (y : Fin m → Fin M → Bool) (c : Bool),
        blockEquiv M (Cube.setBit ((blockEquiv M).symm y) i c) =
        Function.update y k (Function.update (y k) b c) := fun y c => by
      funext k' b'
      change Cube.setBit ((blockEquiv M).symm y) i c ⟨k'.val * M + b'.val, _⟩ = _
      unfold Cube.setBit
      by_cases hkk : k' = k
      · subst hkk
        by_cases hbb : b' = b
        · subst hbb
          have heq : (⟨k.val * M + b.val, by
              have hk := k.isLt; have hb := b.isLt
              calc k.val * M + b.val < k.val * M + M := Nat.add_lt_add_left hb _
                _ = (k.val + 1) * M := by ring
                _ ≤ m * M := Nat.mul_le_mul_right M hk⟩ : Fin (m * M)) = i := Fin.ext hi_eq
          rw [heq]; simp
        · have hne : (⟨k.val * M + b'.val, by
              have hk := k.isLt; have hb := b'.isLt
              calc k.val * M + b'.val < k.val * M + M := Nat.add_lt_add_left hb _
                _ = (k.val + 1) * M := by ring
                _ ≤ m * M := Nat.mul_le_mul_right M hk⟩ : Fin (m * M)) ≠ i := fun h => by
            have hv := congrArg Fin.val h; rw [← hi_eq] at hv; apply hbb; ext; exact Nat.add_left_cancel hv
          rw [Function.update_of_ne hne, Function.update_self, Function.update_of_ne hbb]
          change blockEquiv M ((blockEquiv M).symm y) k b' = y k b'; rw [Equiv.apply_symm_apply]
      · have hne : (⟨k'.val * M + b'.val, by
            have hk := k'.isLt; have hb := b'.isLt
            calc k'.val * M + b'.val < k'.val * M + M := Nat.add_lt_add_left hb _
              _ = (k'.val + 1) * M := by ring
              _ ≤ m * M := Nat.mul_le_mul_right M hk⟩ : Fin (m * M)) ≠ i := fun h => by
          have hv := congrArg Fin.val h; rw [← hi_eq] at hv
          have hk' : k'.val = k.val := by
            have h1 := b'.isLt; have h2 := b.isLt; nlinarith
          exact hkk (Fin.ext hk')
        rw [Function.update_of_ne hne, Function.update_of_ne hkk]
        change blockEquiv M ((blockEquiv M).symm y) k' b' = y k' b'; rw [Equiv.apply_symm_apply]
    -- Split `Fin m → Fin M → Bool` into `(y k, rest)`.
    let e_split : (Fin m → Fin M → Bool) ≃ (Fin M → Bool) × ({k' : Fin m // k' ≠ k} → Fin M → Bool) :=
      { toFun := fun y => (y k, fun k' => y k'.1)
        invFun := fun p k' => if hk : k' = k then p.1 else p.2 ⟨k', hk⟩
        left_inv := fun y => by
          funext k'; by_cases hk : k' = k
          · subst hk; simp
          · simp [hk]
        right_inv := fun ⟨a, rest⟩ => by
          ext1
          · simp
          · funext ⟨k', hk⟩; simp [hk] }
    have hcard_eq : (2 : ℝ) ^ (m * M) = (2 : ℝ) ^ M * Fintype.card ({k' : Fin m // k' ≠ k} → Fin M → Bool) := by
      have h1 : Fintype.card (Fin m → Fin M → Bool) =
          Fintype.card (Fin M → Bool) * Fintype.card ({k' : Fin m // k' ≠ k} → Fin M → Bool) := by
        rw [← Fintype.card_prod]; exact Fintype.card_congr e_split
      have h2 : (Fintype.card (Fin m → Fin M → Bool) : ℝ) = (2 : ℝ) ^ (m * M) := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
            ← pow_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
      have h3 : (Fintype.card (Fin M → Bool) : ℝ) = (2 : ℝ) ^ M := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      rw [← h2, h1, Nat.cast_mul, h3]
    have hnum_le : ∀ rest : ({k' : Fin m // k' ≠ k} → Fin M → Bool),
        (∑ yb : Fin M → Bool,
          if gM M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i false) ≠
             gM M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i true)
          then (1 : ℝ) else 0) ≤
        ((2 : ℝ) ^ b.val)⁻¹ *
        ∑ yb : Fin M → Bool,
          if A (forceSample M k false ((blockEquiv M).symm (e_split.symm (yb, rest)))) ≠
             A (forceSample M k true ((blockEquiv M).symm (e_split.symm (yb, rest))))
          then (1 : ℝ) else 0 := fun rest => by
      let y0 := e_split.symm (fun _ => false, rest)
      have hForce_const : ∀ (c : Bool) (yb : Fin M → Bool),
          forceSample M k c ((blockEquiv M).symm (e_split.symm (yb, rest))) =
          forceSample M k c ((blockEquiv M).symm y0) := fun c yb => by
        have hup : e_split.symm (yb, rest) = Function.update y0 k yb := by
          funext k'; by_cases hk : k' = k <;> simp [hk, e_split, y0]
        rw [hup]; exact hforce_indep M k c y0 yb m
      simp_rw [hForce_const]
      by_cases hdiff : A (forceSample M k false ((blockEquiv M).symm y0)) ≠
          A (forceSample M k true ((blockEquiv M).symm y0))
      · simp only [hdiff, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
        let t : ℝ := 1 - G.condEdgeProbXi ξ p q (pref k.val) (forceAux M k false ((blockEquiv M).symm y0) k.val) (ord k)
        have hcross_imp : ∀ yb : Fin M → Bool,
            gM M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i false) ≠
            gM M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i true) →
            (bitsToNat M (Function.update yb b false) : ℝ) / (2 : ℝ) ^ M < t ∧
            t ≤ (bitsToNat M (Function.update yb b true) : ℝ) / (2 : ℝ) ^ M := by
          intro yb hne
          have hx_eq : ∀ c : Bool,
              Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i c =
              (blockEquiv M).symm (Function.update (e_split.symm (yb, rest)) k (Function.update yb b c)) := by
            intro c; apply (blockEquiv M).injective; rw [hset_eq, Equiv.apply_symm_apply]
            have : e_split.symm (yb, rest) k = yb := by simp [e_split]
            rw [this]
          have hprev_eq : ∀ c : Bool,
              seqAux M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i c) k.val =
              forceAux M k false ((blockEquiv M).symm y0) k.val := by
            intro c
            have h1 : ∀ j ≤ k.val,
                seqAux M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i c) j =
                forceAux M k false ((blockEquiv M).symm y0) j := by
              intro j hj; induction j with
              | zero => rfl
              | succ j ih =>
                have hjm : j < m := lt_of_lt_of_le hj (Nat.le_of_lt k.isLt)
                rw [hseqAux_succ, hforceAux_succ, dif_pos hjm, dif_pos hjm, ih (Nat.le_of_lt hj)]
                have hne_j : (⟨j, hjm⟩ : Fin m) ≠ k := fun h => by
                  have := congrArg Fin.val h; simp at this; omega
                rw [if_neg hne_j, hx_eq c]
                have hu_eq : uVal M ((blockEquiv M).symm (Function.update (e_split.symm (yb, rest)) k (Function.update yb b c))) ⟨j, hjm⟩ =
                    uVal M ((blockEquiv M).symm y0) ⟨j, hjm⟩ := by
                  rw [huVal_eq_div, huVal_eq_div]; congr 3; funext b'
                  change blockEquiv M ((blockEquiv M).symm _) ⟨j, hjm⟩ b' =
                    blockEquiv M ((blockEquiv M).symm y0) ⟨j, hjm⟩ b'
                  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Function.update_of_ne hne_j]
                  simp [e_split, y0, hne_j]
                rw [hu_eq]
            exact h1 k.val le_rfl
          have hbit_eq : ∀ c : Bool,
              seqAux M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i c) (k.val + 1) (ord k) =
              decide (t ≤ (bitsToNat M (Function.update yb b c) : ℝ) / (2 : ℝ) ^ M) := by
            intro c; rw [hseqAux_succ, dif_pos k.isLt]
            simp only [flipTo, Function.update_self, ← hx_eq c, hprev_eq c]
            rw [huVal_eq_div]
            have hblk : (fun b' => (blockEquiv M).symm (Function.update (e_split.symm (yb, rest)) k (Function.update yb b c))
                ⟨k.val * M + b'.val, by
                  have hk := k.isLt; have hb' := b'.isLt
                  calc k.val * M + b'.val < k.val * M + M := Nat.add_lt_add_left hb' _
                    _ = (k.val + 1) * M := by ring
                    _ ≤ m * M := Nat.mul_le_mul_right M hk⟩) = Function.update yb b c := by
              funext b'
              change blockEquiv M ((blockEquiv M).symm _) k b' = _
              rw [Equiv.apply_symm_apply, Function.update_self]
            rw [hx_eq c, hblk]
          have hmono_b : decide (t ≤ (bitsToNat M (Function.update yb b false) : ℝ) / (2 : ℝ) ^ M) ≤
              decide (t ≤ (bitsToNat M (Function.update yb b true) : ℝ) / (2 : ℝ) ^ M) := by
            rw [← hbit_eq false, ← hbit_eq true]
            exact hseq_mono M _ _ (fun j hj => by
              unfold Cube.setBit at hj ⊢
              by_cases hji : j = i
              · subst hji; simp at hj
              · rw [Function.update_of_ne hji] at hj ⊢; exact hj) (k.val + 1) (ord k)
          cases hb0 : decide (t ≤ (bitsToNat M (Function.update yb b false) : ℝ) / (2 : ℝ) ^ M) <;>
          cases hb1 : decide (t ≤ (bitsToNat M (Function.update yb b true) : ℝ) / (2 : ℝ) ^ M)
          · exfalso; apply hne; dsimp only [gM, forceSample]
            rw [hseq_eq_force M _ k false (by rw [hbit_eq, hb0]),
                hseq_eq_force M _ k false (by rw [hbit_eq, hb1]),
                hx_eq false, hx_eq true]
            dsimp only [forceSample]
            rw [hforce_indep M k false _ _ m, hforce_indep M k false _ _ m]
          · constructor
            · exact lt_of_not_ge (of_decide_eq_false hb0)
            · exact of_decide_eq_true hb1
          · rw [hb0, hb1] at hmono_b; exact (Bool.false_ne_true (hmono_b rfl)).elim
          · exfalso; apply hne; dsimp only [gM, forceSample]
            rw [hseq_eq_force M _ k true (by rw [hbit_eq, hb0]),
                hseq_eq_force M _ k true (by rw [hbit_eq, hb1]),
                hx_eq false, hx_eq true]
            dsimp only [forceSample]
            rw [hforce_indep M k true _ _ m, hforce_indep M k true _ _ m]
        have hsum_le : (∑ yb : Fin M → Bool,
            if gM M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i false) ≠
               gM M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i true)
            then (1 : ℝ) else 0) ≤
            ((Finset.univ.filter (fun yb : Fin M → Bool =>
              (bitsToNat M (Function.update yb b false) : ℝ) / (2 : ℝ) ^ M < t ∧
              t ≤ (bitsToNat M (Function.update yb b true) : ℝ) / (2 : ℝ) ^ M)).card : ℝ) := by
          calc _ ≤ ∑ yb : Fin M → Bool,
                if (bitsToNat M (Function.update yb b false) : ℝ) / (2 : ℝ) ^ M < t ∧
                   t ≤ (bitsToNat M (Function.update yb b true) : ℝ) / (2 : ℝ) ^ M then (1 : ℝ) else 0 :=
                Finset.sum_le_sum fun yb _ => by
                  by_cases hne : gM M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i false) ≠
                      gM M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i true)
                  · rw [if_pos hne, if_pos (hcross_imp yb hne)]
                  · rw [if_neg hne]; split_ifs <;> norm_num
            _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcb := hbits_cross M b t
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
        have hcb' : ((Finset.univ.filter (fun yb : Fin M → Bool =>
              (bitsToNat M (Function.update yb b false) : ℝ) / (2 : ℝ) ^ M < t ∧
              t ≤ (bitsToNat M (Function.update yb b true) : ℝ) / (2 : ℝ) ^ M)).card : ℝ) ≤
            ((2 : ℝ) ^ b.val)⁻¹ * (2 : ℝ) ^ M := (div_le_iff₀ h2pos).mp hcb
        exact hsum_le.trans (hcb'.trans_eq (by
          rw [if_pos hdiff, mul_one, mul_comm, ← show ((Finset.univ : Finset (Fin M → Bool)).card : ℝ) = (2 : ℝ) ^ M by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]]))
      · push_neg at hdiff
        have hzero : ∀ yb : Fin M → Bool,
            gM M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i false) =
            gM M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i true) := fun yb => by
          have hs := fun c => hforce_sand M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i c) k
          have hf_eq : ∀ c₁ c₂,
              forceSample M k c₁ (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i c₂) =
              forceSample M k c₁ ((blockEquiv M).symm y0) := fun c₁ c₂ => by
            have hx_eq : Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i c₂ =
                (blockEquiv M).symm (Function.update (e_split.symm (yb, rest)) k (Function.update yb b c₂)) := by
              apply (blockEquiv M).injective; rw [hset_eq, Equiv.apply_symm_apply]
              have : e_split.symm (yb, rest) k = yb := by simp [e_split]
              rw [this]
            dsimp only [forceSample]
            rw [hx_eq, hforce_indep M k c₁]; exact hForce_const c₁ yb
          have hval : ∀ c : Bool,
              gM M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i c) =
              A (forceSample M k false ((blockEquiv M).symm y0)) := fun c => by
            dsimp only [gM]
            cases hA0 : A (forceSample M k false ((blockEquiv M).symm y0))
            · have hA1 : A (forceSample M k true ((blockEquiv M).symm y0)) = false := by rw [← hdiff, hA0]
              cases hAc : A (seqSample M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i c))
              · rfl
              · have := hA_inc _ _ (hs c).2 hAc; rw [hf_eq true c, hA1] at this; cases this
            · exact hA_inc _ _ (by rw [← hf_eq false c]; exact (hs c).1) hA0
          rw [hval false, hval true]
        simp [hzero, hdiff]
    unfold Cube.influence Cube.expect PF
    rw [← Equiv.sum_comp (blockEquiv M).symm, ← Equiv.sum_comp e_split.symm, Fintype.sum_prod_type]
    trans ((∑ rest, ∑ yb : Fin M → Bool,
          if gM M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i false) ≠
             gM M (Cube.setBit ((blockEquiv M).symm (e_split.symm (yb, rest))) i true) then (1 : ℝ) else 0) / (2 : ℝ) ^ (m * M))
    · congr 1; rw [Finset.sum_comm]
    refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun rest _ => hnum_le rest) (by positivity)) ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    apply le_of_eq; congr 2
    rw [← Equiv.sum_comp (blockEquiv M).symm, ← Equiv.sum_comp e_split.symm, Fintype.sum_prod_type, Finset.sum_comm]
  -- Limit of `PF M k` as `M → ∞`: equals `G.fkExpect ξ p q (Δk k)`!
  have hPF_tend : ∀ k : Fin m,
      Filter.Tendsto (fun M : ℕ => PF M k) Filter.atTop (nhds (G.fkExpect ξ p q (Δk k))) := by
    intro k
    -- Rewrite `PF M k` using exact law of `forceSample M k false` and `forceSample M k true`.
    have hforce_law : ∀ (M : ℕ) (c : Bool) (σ : Config E),
        Cube.expect (fun x : Cube.Space (m * M) => @ite ℝ (forceSample M k c x = σ) (Classical.propDecidable _) (1 : ℝ) 0) =
        if σ (ord k) = c then
          ∏ j ∈ Finset.univ.erase k, if σ (ord j) = true then pStep M j σ else 1 - pStep M j σ
        else 0 := by
      intro M c σ
      have hgen : ∀ (j : ℕ), j ≤ m →
          Cube.expect (fun x : Cube.Space (m * M) =>
            @ite ℝ (∀ i : Fin m, i.val < j → forceAux M k c x j (ord i) = σ (ord i)) (Classical.propDecidable _) (1 : ℝ) 0) =
          ∏ i ∈ (Finset.univ.filter (fun i : Fin m => i.val < j)),
            if i = k then (if σ (ord k) = c then (1 : ℝ) else 0)
            else if σ (ord i) = true then pStep M i σ else 1 - pStep M i σ := by
        intro j hj; induction j with
        | zero =>
          simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, Finset.filter_false, Finset.prod_empty]
          have : (fun _ : Cube.Space (m * M) => if True then (1 : ℝ) else 0) = (fun _ => 1) := by
            funext _; simp
          rw [this]; exact Cube.expect_const 1
        | succ j ih =>
          have hjm : j < m := Nat.lt_of_succ_le hj
          let kj : Fin m := ⟨j, hjm⟩
          have hfilt : Finset.univ.filter (fun i : Fin m => i.val < j + 1) =
              insert kj (Finset.univ.filter (fun i : Fin m => i.val < j)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, kj]
            constructor
            · intro h; by_cases hlt : i.val < j
              · exact Or.inr hlt
              · exact Or.inl (Fin.ext (show i.val = j by omega))
            · rintro (rfl | hlt)
              · exact Nat.lt_succ_self j
              · exact Nat.lt_succ_of_lt hlt
          rw [hfilt, Finset.prod_insert (by simp [kj]), ← ih (Nat.le_of_lt hjm)]
          by_cases hkk : kj = k
          · simp only [hkk, ↓reduceIte]
            by_cases hσk : σ (ord k) = c
            · simp only [hσk, ↓reduceIte, one_mul]
              unfold Cube.expect; congr 1
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only; congr 1; apply propext; constructor
              · intro h i hi
                have h1 := h i (Nat.lt_succ_of_lt hi)
                have hne : ord i ≠ ord ⟨j, hjm⟩ := fun heq => by
                  have := congrArg Fin.val (ord.injective heq); change i.val = j at this; omega
                rw [hforceAux_succ, dif_pos hjm] at h1
                change Function.update (forceAux M k c x j) (ord ⟨j, hjm⟩) _ (ord i) = σ (ord i) at h1
                rwa [Function.update_of_ne hne] at h1
              · intro h i hi
                by_cases hlt : i.val < j
                · have hne : ord i ≠ ord ⟨j, hjm⟩ := fun heq => by
                    have := congrArg Fin.val (ord.injective heq); change i.val = j at this; omega
                  rw [hforceAux_succ, dif_pos hjm]
                  change Function.update (forceAux M k c x j) (ord ⟨j, hjm⟩) _ (ord i) = σ (ord i)
                  rw [Function.update_of_ne hne]; exact h i hlt
                · have heq : i = kj := Fin.ext (by change i.val = j; omega)
                  subst heq; rw [hforceAux_succ, dif_pos hjm]
                  change Function.update (forceAux M k c x j) (ord kj) (if kj = k then c else _) (ord kj) = σ (ord kj)
                  rw [Function.update_self, if_pos hkk]
                  have hσkj : σ (ord kj) = c := by rw [hkk]; exact hσk
                  exact hσkj.symm
            · simp only [hσk, ↓reduceIte, zero_mul]
              unfold Cube.expect; rw [div_eq_zero_iff]; left
              refine Finset.sum_eq_zero fun x _ => ?_
              rw [if_neg]; intro h
              have h1 := h kj (Nat.lt_succ_self j)
              rw [hforceAux_succ, dif_pos hjm] at h1
              change Function.update (forceAux M k c x j) (ord kj) (if kj = k then c else _) (ord kj) = σ (ord kj) at h1
              rw [Function.update_self, if_pos hkk] at h1
              have hσkj : σ (ord kj) = c := h1.symm
              exact hσk (by rwa [← hkk])
          · simp only [hkk, ↓reduceIte]
            -- Identical block-`kj` averaging to `hlaw_seq`!
            let fPrev (y : Fin m → Fin M → Bool) : Prop :=
              ∀ i : Fin m, i.val < j → forceAux M k c ((blockEquiv M).symm y) j (ord i) = σ (ord i)
            have hprev_indep : ∀ (y : Fin m → Fin M → Bool) (yb : Fin M → Bool),
                forceAux M k c ((blockEquiv M).symm (Function.update y kj yb)) j =
                forceAux M k c ((blockEquiv M).symm y) j := by
              intro y yb
              have hind : ∀ t ≤ j, forceAux M k c ((blockEquiv M).symm (Function.update y kj yb)) t =
                  forceAux M k c ((blockEquiv M).symm y) t := by
                intro t ht; induction t with
                | zero => rfl
                | succ t iht =>
                  have htm : t < m := by omega
                  rw [hforceAux_succ, hforceAux_succ, dif_pos htm, dif_pos htm, iht (Nat.le_of_lt ht)]
                  by_cases htk : (⟨t, htm⟩ : Fin m) = k
                  · rw [if_pos htk, if_pos htk]
                  · rw [if_neg htk, if_neg htk]
                    have hne : (⟨t, htm⟩ : Fin m) ≠ kj := fun h => by
                      have := congrArg Fin.val h; simp [kj] at this; omega
                    have hu_eq : uVal M ((blockEquiv M).symm (Function.update y kj yb)) ⟨t, htm⟩ =
                        uVal M ((blockEquiv M).symm y) ⟨t, htm⟩ := by
                      rw [huVal_eq_div, huVal_eq_div]; congr 3; funext b'
                      change blockEquiv M ((blockEquiv M).symm _) ⟨t, htm⟩ b' =
                        blockEquiv M ((blockEquiv M).symm y) ⟨t, htm⟩ b'
                      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Function.update_of_ne hne]
                    rw [hu_eq]
              exact hind j le_rfl
            have hpk_eq_σ : ∀ (y : Fin m → Fin M → Bool), fPrev y →
                G.condEdgeProbXi ξ p q (pref j) (forceAux M k c ((blockEquiv M).symm y) j) (ord kj) =
                G.condEdgeProbXi ξ p q (pref j) σ (ord kj) := fun y hy => by
              unfold condEdgeProbXi
              have hiff : ∀ ω' : Config E,
                  (∀ e' ∈ pref j, ω' e' = forceAux M k c ((blockEquiv M).symm y) j e') ↔
                  (∀ e' ∈ pref j, ω' e' = σ e') := fun ω' =>
                forall₂_congr fun e' he' => by
                  have hlt : (ord.symm e').val < j := (Finset.mem_filter.mp he').2
                  have := hy (ord.symm e') hlt; rw [ord.apply_symm_apply] at this; rw [this]
              simp_rw [hiff]
            have hsum_avg : ∀ (h : (Fin m → Fin M → Bool) → ℝ),
                (∑ y : Fin m → Fin M → Bool, h y) =
                (∑ y : Fin m → Fin M → Bool, ∑ yb : Fin M → Bool, h (Function.update y kj yb)) / (2 : ℝ) ^ M := by
              intro h
              have heq_f : ∀ yb₀ : Fin M → Bool,
                  (∑ y : Fin m → Fin M → Bool, h (Function.update y kj yb₀)) =
                  (2 : ℝ) ^ M * ∑ y : Fin m → Fin M → Bool, if y kj = yb₀ then h y else 0 := fun yb₀ => by
                let e_split : (Fin m → Fin M → Bool) ≃ (Fin M → Bool) × ({i : Fin m // i ≠ kj} → Fin M → Bool) :=
                  { toFun := fun y => (y kj, fun i => y i.1)
                    invFun := fun p i => if hi : i = kj then p.1 else p.2 ⟨i, hi⟩
                    left_inv := fun y => by
                      funext i; by_cases hi : i = kj
                      · subst hi; simp
                      · simp [hi]
                    right_inv := fun ⟨a, b'⟩ => by
                      ext1
                      · simp
                      · funext ⟨i, hi⟩; simp [hi] }
                rw [← Equiv.sum_comp e_split.symm, Fintype.sum_prod_type]
                rw [← Equiv.sum_comp e_split.symm, Fintype.sum_prod_type]
                have hL : ∑ a : Fin M → Bool, ∑ b', h (Function.update (e_split.symm (a, b')) kj yb₀) =
                    (2 : ℝ) ^ M * ∑ b', h (e_split.symm (yb₀, b')) := by
                  have hup : ∀ a b', Function.update (e_split.symm (a, b')) kj yb₀ = e_split.symm (yb₀, b') := by
                    intro a b'; funext i; by_cases hi : i = kj <;> simp [hi, e_split]
                  simp_rw [hup, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
                have hR : ∑ a : Fin M → Bool, ∑ b', (if e_split.symm (a, b') kj = yb₀ then h (e_split.symm (a, b')) else 0) =
                    ∑ b', h (e_split.symm (yb₀, b')) := by
                  have : ∀ a b', (if e_split.symm (a, b') kj = yb₀ then h (e_split.symm (a, b')) else 0) =
                      if a = yb₀ then h (e_split.symm (a, b')) else 0 := fun a b' => by simp [e_split]
                  simp_rw [this]
                  rw [Finset.sum_eq_single yb₀ (fun a _ hne => Finset.sum_eq_zero fun b' _ => by simp [hne]) (by simp)]
                  simp
                rw [hL, hR]
              rw [Finset.sum_comm]; simp_rw [heq_f, ← Finset.mul_sum]; rw [Finset.sum_comm]
              have hsum_all : ∑ y : Fin m → Fin M → Bool, ∑ yb₀ : Fin M → Bool, (if y kj = yb₀ then h y else 0) =
                  ∑ y : Fin m → Fin M → Bool, h y :=
                Finset.sum_congr rfl fun y _ => by
                  rw [Finset.sum_eq_single (y kj) (fun yb _ hne => by simp [hne.symm]) (by simp)]; simp
              rw [hsum_all]
              have h2ne : (2 : ℝ) ^ M ≠ 0 := by positivity
              field_simp
            unfold Cube.expect
            rw [← Equiv.sum_comp (blockEquiv M).symm, ← Equiv.sum_comp (blockEquiv M).symm]
            rw [hsum_avg]
            have hstep_y : ∀ y : Fin m → Fin M → Bool,
                ∑ yb : Fin M → Bool,
                  (if ∀ i : Fin m, i.val < j + 1 →
                    forceAux M k c ((blockEquiv M).symm (Function.update y kj yb)) (j + 1) (ord i) = σ (ord i)
                  then (1 : ℝ) else 0) =
                (2 : ℝ) ^ M *
                  (if σ (ord kj) = true then pStep M kj σ else 1 - pStep M kj σ) *
                  (@ite ℝ (fPrev y) (Classical.propDecidable _) (1 : ℝ) 0) := fun y => by
              have hiff_y : ∀ yb : Fin M → Bool,
                  (∀ i : Fin m, i.val < j + 1 →
                    forceAux M k c ((blockEquiv M).symm (Function.update y kj yb)) (j + 1) (ord i) = σ (ord i)) ↔
                  fPrev y ∧ decide (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                    (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M) = σ (ord kj) := fun yb => by
                constructor
                · intro h
                  have hf : fPrev y := fun i hi => by
                    have h1 := h i (Nat.lt_succ_of_lt hi)
                    have hne : ord i ≠ ord ⟨j, hjm⟩ := fun heq => by
                      have := congrArg Fin.val (ord.injective heq); change i.val = j at this; omega
                    rw [hforceAux_succ, dif_pos hjm] at h1
                    change Function.update (forceAux M k c ((blockEquiv M).symm (Function.update y kj yb)) j) (ord ⟨j, hjm⟩) _ (ord i) = σ (ord i) at h1
                    rw [Function.update_of_ne hne, hprev_indep y yb] at h1; exact h1
                  refine ⟨hf, ?_⟩
                  have h1 := h kj (Nat.lt_succ_self j)
                  rw [hforceAux_succ, dif_pos hjm] at h1
                  change Function.update (forceAux M k c ((blockEquiv M).symm (Function.update y kj yb)) j) (ord kj) (if kj = k then c else decide (1 - G.condEdgeProbXi ξ p q (pref j) (forceAux M k c ((blockEquiv M).symm (Function.update y kj yb)) j) (ord kj) ≤ uVal M ((blockEquiv M).symm (Function.update y kj yb)) kj)) (ord kj) = σ (ord kj) at h1
                  rw [Function.update_self, if_neg hkk, hprev_indep y yb, hpk_eq_σ y hf, huVal_eq_div] at h1
                  have hblk : (fun b' => (blockEquiv M).symm (Function.update y kj yb)
                      ⟨kj.val * M + b'.val, by
                        have hk := kj.isLt; have hb' := b'.isLt
                        calc kj.val * M + b'.val < kj.val * M + M := Nat.add_lt_add_left hb' _
                          _ = (kj.val + 1) * M := by ring
                          _ ≤ m * M := Nat.mul_le_mul_right M hk⟩) = yb := by
                    funext b'; change blockEquiv M ((blockEquiv M).symm (Function.update y kj yb)) kj b' = yb b'
                    rw [Equiv.apply_symm_apply, Function.update_self]
                  rwa [hblk] at h1
                · rintro ⟨hf, hd⟩ i hi
                  by_cases hlt : i.val < j
                  · have hne : ord i ≠ ord ⟨j, hjm⟩ := fun heq => by
                      have := congrArg Fin.val (ord.injective heq); change i.val = j at this; omega
                    rw [hforceAux_succ, dif_pos hjm]
                    change Function.update (forceAux M k c ((blockEquiv M).symm (Function.update y kj yb)) j) (ord ⟨j, hjm⟩) _ (ord i) = σ (ord i)
                    rw [Function.update_of_ne hne, hprev_indep y yb]; exact hf i hlt
                  · have heq : i = kj := Fin.ext (by change i.val = j; omega)
                    subst heq; rw [hforceAux_succ, dif_pos hjm]
                    change Function.update (forceAux M k c ((blockEquiv M).symm (Function.update y kj yb)) j) (ord kj) (if kj = k then c else decide (1 - G.condEdgeProbXi ξ p q (pref j) (forceAux M k c ((blockEquiv M).symm (Function.update y kj yb)) j) (ord kj) ≤ uVal M ((blockEquiv M).symm (Function.update y kj yb)) kj)) (ord kj) = σ (ord kj)
                    rw [Function.update_self, if_neg hkk, hprev_indep y yb, hpk_eq_σ y hf, huVal_eq_div]
                    have hblk : (fun b' => (blockEquiv M).symm (Function.update y kj yb)
                        ⟨kj.val * M + b'.val, by
                          have hk := kj.isLt; have hb' := b'.isLt
                          calc kj.val * M + b'.val < kj.val * M + M := Nat.add_lt_add_left hb' _
                            _ = (kj.val + 1) * M := by ring
                            _ ≤ m * M := Nat.mul_le_mul_right M hk⟩) = yb := by
                      funext b'; change blockEquiv M ((blockEquiv M).symm (Function.update y kj yb)) kj b' = yb b'
                      rw [Equiv.apply_symm_apply, Function.update_self]
                    rw [hblk]; exact hd
              simp_rw [hiff_y]
              by_cases hf : fPrev y
              · simp only [hf, true_and, ↓reduceIte, mul_one]
                have h2ne : (2 : ℝ) ^ M ≠ 0 := by positivity
                cases hσj : σ (ord kj)
                · simp only [Bool.false_eq_true, ↓reduceIte, pStep, kj]
                  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M → Bool)))
                    (fun yb : Fin M → Bool => 1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                      (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M)
                  have hsum_f : (∑ yb : Fin M → Bool,
                      if decide (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                        (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M) = false then (1 : ℝ) else 0) =
                      ((Finset.univ.filter (fun yb : Fin M → Bool =>
                        ¬ (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                          (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M))).card : ℝ) := by
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                    exact congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card
                      (Finset.filter_congr fun _ _ => decide_eq_false_iff_not))
                  rw [hsum_f]
                  have htot : ((Finset.univ : Finset (Fin M → Bool)).card : ℝ) = (2 : ℝ) ^ M := by
                    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
                  have hcast : ((Finset.univ.filter (fun yb : Fin M → Bool =>
                        1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                          (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M)).card : ℝ) +
                      ((Finset.univ.filter (fun yb : Fin M → Bool =>
                        ¬ (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                          (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M))).card : ℝ) = (2 : ℝ) ^ M := by
                    have hnat : (Finset.univ.filter (fun yb : Fin M → Bool =>
                        1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                          (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M)).card +
                      (Finset.univ.filter (fun yb : Fin M → Bool =>
                        ¬ (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                          (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M))).card = (Finset.univ : Finset (Fin M → Bool)).card :=
                      Finset.card_filter_add_card_filter_not _
                    have h1 : (((Finset.univ.filter (fun yb : Fin M → Bool =>
                        1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                          (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M)).card +
                      (Finset.univ.filter (fun yb : Fin M → Bool =>
                        ¬ (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                          (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M))).card : ℕ) : ℝ) = ((Finset.univ : Finset (Fin M → Bool)).card : ℝ) := by
                      exact_mod_cast hnat
                    rw [Nat.cast_add] at h1; linarith
                  have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
                  have hcast' : ((Finset.univ.filter (fun yb : Fin M → Bool =>
                        1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                          (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M)).card : ℝ) +
                      ((Finset.univ.filter (fun yb : Fin M → Bool =>
                        ¬ (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                          (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M))).card : ℝ) = (2 : ℝ) ^ M := hcast
                  have hcard_mul : (Finset.univ.filter (fun yb : Fin M → Bool =>
                        (2 : ℝ) ^ M * (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj)) ≤
                          (bitsToNat M yb : ℝ))).card =
                      (Finset.univ.filter (fun yb : Fin M → Bool =>
                        1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                          (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M)).card := by
                    congr 1; ext yb; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [mul_comm]; exact (le_div_iff₀ h2pos).symm
                  have hcard_not : (Finset.univ.filter (fun yb : Fin M → Bool =>
                        ¬ (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj)) * (2 : ℝ) ^ M ≤
                          (bitsToNat M yb : ℝ))).card =
                      (Finset.univ.filter (fun yb : Fin M → Bool =>
                        ¬ (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                          (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M))).card := by
                    congr 1; ext yb; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact not_congr (le_div_iff₀ h2pos).symm
                  field_simp
                  rw [hcard_mul, hcard_not]
                  linarith [hcast]
                · simp only [↓reduceIte, pStep, kj]
                  have hsum_t : (∑ yb : Fin M → Bool,
                      if decide (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                        (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M) = true then (1 : ℝ) else 0) =
                      ((Finset.univ.filter (fun yb : Fin M → Bool =>
                        1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                          (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M)).card : ℝ) := by
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                    exact congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card
                      (Finset.filter_congr fun _ _ => decide_eq_true_iff))
                  have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
                  have hcard_mul : (Finset.univ.filter (fun yb : Fin M → Bool =>
                        (2 : ℝ) ^ M * (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj)) ≤
                          (bitsToNat M yb : ℝ))).card =
                      (Finset.univ.filter (fun yb : Fin M → Bool =>
                        1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj) ≤
                          (bitsToNat M yb : ℝ) / (2 : ℝ) ^ M)).card := by
                    congr 1; ext yb; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [mul_comm]; exact (le_div_iff₀ h2pos).symm
                  rw [hsum_t]; field_simp
                  have hcard_mul' : (Finset.univ.filter (fun yb : Fin M → Bool =>
                        (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj)) * (2 : ℝ) ^ M ≤
                          (bitsToNat M yb : ℝ))).card =
                      (Finset.univ.filter (fun yb : Fin M → Bool =>
                        (2 : ℝ) ^ M * (1 - G.condEdgeProbXi ξ p q (pref j) σ (ord kj)) ≤
                          (bitsToNat M yb : ℝ))).card := by
                    congr 1; ext yb; rw [mul_comm]
                  exact_mod_cast hcard_mul'
              · simp [hf]
            trans (∑ y : Fin m → Fin M → Bool, (2 : ℝ) ^ M *
                  (if σ (ord kj) = true then pStep M kj σ else 1 - pStep M kj σ) *
                  (@ite ℝ (fPrev y) (Classical.propDecidable _) (1 : ℝ) 0)) / (2 : ℝ) ^ M / (2 : ℝ) ^ (m * M)
            · exact congrArg (fun x => x / (2 : ℝ) ^ M / (2 : ℝ) ^ (m * M))
                (Finset.sum_congr rfl fun y _ => by
                  refine (Finset.sum_congr rfl fun yb _ => ?_).trans (hstep_y y)
                  exact by congr 1)
            · rw [← Finset.mul_sum]
              have h2ne : (2 : ℝ) ^ M ≠ 0 := by positivity
              field_simp
              exact congrArg _ (Finset.sum_congr rfl fun y _ => by dsimp only [fPrev])
      have hfin := hgen m le_rfl
      have hfilt_univ : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ => i.isLt
      have hcond_eq : ∀ x : Cube.Space (m * M),
          (∀ i : Fin m, i.val < m → forceAux M k c x m (ord i) = σ (ord i)) ↔
          forceSample M k c x = σ := fun x =>
        ⟨fun h => funext fun e => by have := h (ord.symm e) (ord.symm e).isLt; rwa [ord.apply_symm_apply] at this,
         fun h i _ => by dsimp only [forceSample] at h; rw [h]⟩
      rw [hfilt_univ] at hfin
      have hfin' : Cube.expect (fun x : Cube.Space (m * M) =>
          @ite ℝ (forceSample M k c x = σ) (Classical.propDecidable _) (1 : ℝ) 0) =
          ∏ i : Fin m, if i = k then (if σ (ord k) = c then 1 else 0)
            else if σ (ord i) = true then pStep M i σ else 1 - pStep M i σ := by
        rw [← hfin]; unfold Cube.expect; congr 1
        refine Finset.sum_congr rfl fun x _ => by
          dsimp only
          split_ifs <;> try rfl
          all_goals simp_all [hcond_eq x]
      rw [hfin', ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [↓reduceIte]
      by_cases hσk : σ (ord k) = c
      · rw [if_pos hσk, if_pos hσk, one_mul]
        exact Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
      · rw [if_neg hσk, if_neg hσk, zero_mul]
    -- Exact formula for `PF M k` as `E_M[A(forceSample M k true)] - E_M[A(forceSample M k false)]`.
    have hPF_diff : ∀ M : ℕ, PF M k =
        (∑ σ : Config E, (if A σ = true then (1 : ℝ) else 0) *
          Cube.expect (fun x => @ite ℝ (forceSample M k true x = σ) (Classical.propDecidable _) (1 : ℝ) 0)) -
        (∑ σ : Config E, (if A σ = true then (1 : ℝ) else 0) *
          Cube.expect (fun x => @ite ℝ (forceSample M k false x = σ) (Classical.propDecidable _) (1 : ℝ) 0)) := fun M => by
      have hpt : ∀ x : Cube.Space (m * M),
          (if A (forceSample M k false x) ≠ A (forceSample M k true x) then (1 : ℝ) else 0) =
          (if A (forceSample M k true x) = true then (1 : ℝ) else 0) -
          (if A (forceSample M k false x) = true then (1 : ℝ) else 0) := fun x => by
        have hle : forceSample M k false x ≤ forceSample M k true x :=
          fun e he => (hforce_sand M x k).2 e ((hforce_sand M x k).1 e he)
        cases h0 : A (forceSample M k false x) <;> cases h1 : A (forceSample M k true x)
        · simp
        · simp
        · have := hA_inc _ _ hle h0; rw [h1] at this; cases this
        · simp
      have hsum_A : ∀ c : Bool, Cube.expect (fun x => if A (forceSample M k c x) = true then (1 : ℝ) else 0) =
          ∑ σ : Config E, (if A σ = true then (1 : ℝ) else 0) *
            Cube.expect (fun x => @ite ℝ (forceSample M k c x = σ) (Classical.propDecidable _) (1 : ℝ) 0) := fun c => by
        unfold Cube.expect
        rw [show (∑ σ : Config E, (if A σ = true then (1 : ℝ) else 0) *
              ((∑ x : Cube.Space (m * M), @ite ℝ (forceSample M k c x = σ) (Classical.propDecidable _) (1 : ℝ) 0) / (2 : ℝ) ^ (m * M))) =
            ∑ σ : Config E, (∑ x : Cube.Space (m * M), (if A σ = true then (1 : ℝ) else 0) *
              @ite ℝ (forceSample M k c x = σ) (Classical.propDecidable _) (1 : ℝ) 0) / (2 : ℝ) ^ (m * M) from
          Finset.sum_congr rfl fun σ _ => by rw [← mul_div_assoc, Finset.mul_sum]]
        rw [← Finset.sum_div]
        congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (forceSample M k c x) (fun σ _ hne => by rw [if_neg (Ne.symm hne), mul_zero]) (by simp)]
        rw [if_pos rfl, mul_one]
      dsimp only [PF]; simp_rw [hpt]
      have hsub_eq : Cube.expect (fun x : Cube.Space (m * M) =>
          (if A (forceSample M k true x) = true then (1 : ℝ) else 0) -
          (if A (forceSample M k false x) = true then (1 : ℝ) else 0)) =
        Cube.expect (fun x => if A (forceSample M k true x) = true then (1 : ℝ) else 0) -
        Cube.expect (fun x => if A (forceSample M k false x) = true then (1 : ℝ) else 0) := by
        unfold Cube.expect; rw [Finset.sum_sub_distrib, sub_div]
      rw [hsub_eq, hsum_A true, hsum_A false]
    -- Exact FK identity: `fkExpect (Δk k) = ∑ σ, fA σ * (exact force law true - exact force law false)`.
    have hEΔ_exact : G.fkExpect ξ p q (Δk k) =
        (∑ σ : Config E, fA σ * (if σ (ord k) = true then
            ∏ j ∈ Finset.univ.erase k, if σ (ord j) = true then G.condEdgeProbXi ξ p q (pref j.val) σ (ord j)
              else 1 - G.condEdgeProbXi ξ p q (pref j.val) σ (ord j)
          else 0)) -
        (∑ σ : Config E, fA σ * (if σ (ord k) = false then
            ∏ j ∈ Finset.univ.erase k, if σ (ord j) = true then G.condEdgeProbXi ξ p q (pref j.val) σ (ord j)
              else 1 - G.condEdgeProbXi ξ p q (pref j.val) σ (ord j)
          else 0)) := by
      have hterm_c : ∀ c : Bool,
          G.fkExpect ξ p q (fun ω =>
            G.condExpectXi ξ p q (insert (ord k) (pref k.val)) (flipTo ω (ord k) c) fA) =
          ∑ σ : Config E, fA σ * (if σ (ord k) = c then
            ∏ j ∈ Finset.univ.erase k, if σ (ord j) = true then G.condEdgeProbXi ξ p q (pref j.val) σ (ord j)
              else 1 - G.condEdgeProbXi ξ p q (pref j.val) σ (ord j)
          else 0) := by
        intro c
        -- Expand by prefix equivalence class `τ` on `pref k.val`.
        have hprob_c : ∀ σ : Config E,
            (if σ (ord k) = c then
              ∏ j ∈ Finset.univ.erase k, if σ (ord j) = true then G.condEdgeProbXi ξ p q (pref j.val) σ (ord j)
                else 1 - G.condEdgeProbXi ξ p q (pref j.val) σ (ord j)
            else 0) =
            G.fkEventProb ξ p q (fun ω => ∀ e' ∈ pref k.val, ω e' = σ e') *
            ((if ∀ e' ∈ insert (ord k) (pref k.val), σ e' = flipTo σ (ord k) c e' then G.fkWeight ξ p q σ else 0) /
              (∑ ω' : Config E, if ∀ e' ∈ insert (ord k) (pref k.val), ω' e' = flipTo σ (ord k) c e' then G.fkWeight ξ p q ω' else 0)) := by
          intro σ
          have hprob_eq := hlaw_exact σ
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)] at hprob_eq
          by_cases hσk : σ (ord k) = c
          · rw [if_pos hσk]
            have hmatch : ∀ e' ∈ insert (ord k) (pref k.val), σ e' = flipTo σ (ord k) c e' := fun e' he' => by
              rcases Finset.mem_insert.mp he' with rfl | hm
              · simp [flipTo, hσk]
              · have hne : e' ≠ ord k := fun h => hnot_mem_pref k (h ▸ hm)
                simp [flipTo, Function.update_of_ne hne]
            rw [if_pos hmatch]
            have hZ_pos : 0 < G.fkZ ξ p q := G.fkZ_pos ξ hp0 hp1 hq0
            have hZp_pos := G.condEdgeZ_pos ξ hp0 hp1 hq0 (pref k.val) σ
            have hZkc_pos := G.condEdgeZ_pos ξ hp0 hp1 hq0 (insert (ord k) (pref k.val)) (flipTo σ (ord k) c)
            have hP_pref : G.fkEventProb ξ p q (fun ω => ∀ e' ∈ pref k.val, ω e' = σ e') =
                (∑ ω' : Config E, if ∀ e' ∈ pref k.val, ω' e' = σ e' then G.fkWeight ξ p q ω' else 0) / G.fkZ ξ p q := by
              unfold fkEventProb fkProb; rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
            have hcond_k : (if σ (ord k) = true then G.condEdgeProbXi ξ p q (pref k.val) σ (ord k)
                else 1 - G.condEdgeProbXi ξ p q (pref k.val) σ (ord k)) =
                (∑ ω' : Config E, if ∀ e' ∈ insert (ord k) (pref k.val), ω' e' = flipTo σ (ord k) c e' then
                  G.fkWeight ξ p q ω' else 0) /
                (∑ ω' : Config E, if ∀ e' ∈ pref k.val, ω' e' = σ e' then G.fkWeight ξ p q ω' else 0) := by
              unfold condEdgeProbXi
              have hiff : ∀ ω' : Config E, (∀ e' ∈ insert (ord k) (pref k.val), ω' e' = flipTo σ (ord k) c e') ↔
                  (∀ e' ∈ pref k.val, ω' e' = σ e') ∧ ω' (ord k) = c := fun ω' => by
                constructor
                · intro h; refine ⟨fun e' he' => ?_, by simpa [flipTo] using h (ord k) (Finset.mem_insert_self _ _)⟩
                  have hne : e' ≠ ord k := fun heq => hnot_mem_pref k (heq ▸ he')
                  simpa [flipTo, Function.update_of_ne hne] using h e' (Finset.mem_insert_of_mem he')
                · rintro ⟨h1, h2⟩ e' he'
                  rcases Finset.mem_insert.mp he' with rfl | hm
                  · simpa [flipTo] using h2
                  · have hne : e' ≠ ord k := fun heq => hnot_mem_pref k (heq ▸ hm)
                    simpa [flipTo, Function.update_of_ne hne] using h1 e' hm
              simp_rw [hiff]
              cases c
              · have hσf : σ (ord k) = false := hσk
                simp only [hσf, Bool.false_eq_true, ↓reduceIte]
                have hsub : (∑ ω' : Config E, if (∀ e' ∈ pref k.val, ω' e' = σ e') ∧ ω' (ord k) = false then
                      G.fkWeight ξ p q ω' else 0) =
                    (∑ ω' : Config E, if ∀ e' ∈ pref k.val, ω' e' = σ e' then G.fkWeight ξ p q ω' else 0) -
                    (∑ ω' : Config E, if (∀ e' ∈ pref k.val, ω' e' = σ e') ∧ ω' (ord k) = true then
                      G.fkWeight ξ p q ω' else 0) := by
                  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ω' _ => ?_
                  by_cases hm : ∀ e' ∈ pref k.val, ω' e' = σ e'
                  · cases hω' : ω' (ord k) <;> simp [hm, hω']
                  · simp [hm]
                rw [hsub]; field_simp
              · simp [hσk]
            have hpk_pos : 0 < (if σ (ord k) = true then G.condEdgeProbXi ξ p q (pref k.val) σ (ord k)
                else 1 - G.condEdgeProbXi ξ p q (pref k.val) σ (ord k)) := by
              rw [hcond_k]; exact div_pos hZkc_pos hZp_pos
            rw [hP_pref]; unfold fkProb at hprob_eq
            have : G.fkWeight ξ p q σ / G.fkZ ξ p q =
                (if σ (ord k) = true then G.condEdgeProbXi ξ p q (pref k.val) σ (ord k)
                  else 1 - G.condEdgeProbXi ξ p q (pref k.val) σ (ord k)) *
                ∏ j ∈ Finset.univ.erase k, if σ (ord j) = true then G.condEdgeProbXi ξ p q (pref j.val) σ (ord j)
                  else 1 - G.condEdgeProbXi ξ p q (pref j.val) σ (ord j) := hprob_eq
            rw [hcond_k] at this
            have hcancel : (∑ ω' : Config E, if ∀ e' ∈ pref k.val, ω' e' = σ e' then G.fkWeight ξ p q ω' else 0) / G.fkZ ξ p q *
                (G.fkWeight ξ p q σ / ∑ ω' : Config E, if ∀ e' ∈ insert (ord k) (pref k.val), ω' e' = flipTo σ (ord k) c e' then
                  G.fkWeight ξ p q ω' else 0) =
                G.fkWeight ξ p q σ / G.fkZ ξ p q /
                ((∑ ω' : Config E, if ∀ e' ∈ insert (ord k) (pref k.val), ω' e' = flipTo σ (ord k) c e' then
                  G.fkWeight ξ p q ω' else 0) /
                 (∑ ω' : Config E, if ∀ e' ∈ pref k.val, ω' e' = σ e' then G.fkWeight ξ p q ω' else 0)) := by
              field_simp
            rw [hcancel, this]; field_simp
          · rw [if_neg hσk]
            have hnm : ¬ ∀ e' ∈ insert (ord k) (pref k.val), σ e' = flipTo σ (ord k) c e' := fun h => by
              have := h (ord k) (Finset.mem_insert_self _ _); simp [flipTo] at this; exact hσk this
            rw [if_neg hnm, zero_div, mul_zero]
        simp_rw [hprob_c]
        unfold fkExpect condExpectXi
        have hLHS : ∑ ω : Config E, G.fkProb ξ p q ω *
              ((∑ σ : Config E, if ∀ e' ∈ insert (ord k) (pref k.val), σ e' = flipTo ω (ord k) c e' then
                  G.fkWeight ξ p q σ * fA σ else 0) /
               (∑ ω' : Config E, if ∀ e' ∈ insert (ord k) (pref k.val), ω' e' = flipTo ω (ord k) c e' then
                  G.fkWeight ξ p q ω' else 0)) =
            ∑ σ : Config E, fA σ *
              ∑ ω : Config E, G.fkProb ξ p q ω *
                ((if ∀ e' ∈ insert (ord k) (pref k.val), σ e' = flipTo ω (ord k) c e' then
                    G.fkWeight ξ p q σ else 0) /
                 (∑ ω' : Config E, if ∀ e' ∈ insert (ord k) (pref k.val), ω' e' = flipTo ω (ord k) c e' then
                    G.fkWeight ξ p q ω' else 0)) := by
          have : ∀ ω : Config E, G.fkProb ξ p q ω *
                ((∑ σ : Config E, if ∀ e' ∈ insert (ord k) (pref k.val), σ e' = flipTo ω (ord k) c e' then
                    G.fkWeight ξ p q σ * fA σ else 0) /
                 (∑ ω' : Config E, if ∀ e' ∈ insert (ord k) (pref k.val), ω' e' = flipTo ω (ord k) c e' then
                    G.fkWeight ξ p q ω' else 0)) =
              ∑ σ : Config E, fA σ * (G.fkProb ξ p q ω *
                ((if ∀ e' ∈ insert (ord k) (pref k.val), σ e' = flipTo ω (ord k) c e' then
                    G.fkWeight ξ p q σ else 0) /
                 (∑ ω' : Config E, if ∀ e' ∈ insert (ord k) (pref k.val), ω' e' = flipTo ω (ord k) c e' then
                    G.fkWeight ξ p q ω' else 0))) := fun ω => by
            rw [Finset.sum_div, Finset.mul_sum]
            exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
          simp_rw [this]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ => by rw [← Finset.mul_sum]
        rw [hLHS]; refine Finset.sum_congr rfl fun σ _ => ?_; congr 1
        unfold fkEventProb; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hm : ∀ e' ∈ pref k.val, ω e' = σ e'
        · rw [if_pos hm]
          have hiff_ins : ∀ ω' : Config E,
              (∀ e' ∈ insert (ord k) (pref k.val), ω' e' = flipTo ω (ord k) c e') ↔
              (∀ e' ∈ insert (ord k) (pref k.val), ω' e' = flipTo σ (ord k) c e') := fun ω' =>
            forall₂_congr fun e' he' => by
              rcases Finset.mem_insert.mp he' with rfl | hmem
              · simp [flipTo]
              · have hne : e' ≠ ord k := fun heq => hnot_mem_pref k (heq ▸ hmem)
                simp [flipTo, Function.update_of_ne hne, hm e' hmem]
          simp_rw [hiff_ins]
        · rw [if_neg hm, zero_mul]
          have hnm : ¬ ∀ e' ∈ insert (ord k) (pref k.val), σ e' = flipTo ω (ord k) c e' := fun h =>
            hm fun e' he' => by
              have hne : e' ≠ ord k := fun heq => hnot_mem_pref k (heq ▸ he')
              have := h e' (Finset.mem_insert_of_mem he')
              simp [flipTo, Function.update_of_ne hne] at this; exact this.symm
          rw [if_neg hnm, zero_div, mul_zero]
      have hsub : G.fkExpect ξ p q (Δk k) =
          G.fkExpect ξ p q (fun ω =>
            G.condExpectXi ξ p q (insert (ord k) (pref k.val)) (flipTo ω (ord k) true) fA) -
          G.fkExpect ξ p q (fun ω =>
            G.condExpectXi ξ p q (insert (ord k) (pref k.val)) (flipTo ω (ord k) false) fA) := by
        unfold fkExpect; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω _ => by dsimp only [Δk]; ring
      rw [hsub, hterm_c true, hterm_c false]
    simp_rw [hPF_diff, hforce_law, hEΔ_exact]
    refine Filter.Tendsto.sub ?_ ?_
    · refine tendsto_sum_local Finset.univ _ _ fun σ _ => Filter.Tendsto.const_mul _ ?_
      by_cases hσk : σ (ord k) = true
      · simp_rw [if_pos hσk]
        exact tendsto_prod_local _ _ _ fun j _ => by
          by_cases hj : σ (ord j) = true
          · simp_rw [if_pos hj]; exact hpStep_tend j σ
          · simp_rw [if_neg hj]; exact tendsto_const_nhds.sub (hpStep_tend j σ)
      · simp_rw [if_neg hσk]; exact tendsto_const_nhds
    · refine tendsto_sum_local Finset.univ _ _ fun σ _ => Filter.Tendsto.const_mul _ ?_
      by_cases hσk : σ (ord k) = false
      · simp_rw [if_pos hσk]
        exact tendsto_prod_local _ _ _ fun j _ => by
          by_cases hj : σ (ord j) = true
          · simp_rw [if_pos hj]; exact hpStep_tend j σ
          · simp_rw [if_neg hj]; exact tendsto_const_nhds.sub (hpStep_tend j σ)
      · simp_rw [if_neg hσk]; exact tendsto_const_nhds
  -- Assemble Talagrand's inequality for each `M ≥ 1` and pass `M → ∞`!
  set c_fe := cfe
  have hpref_sum_le : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r),
      G.fkCov ξ p q fA (fun ω => if ω (ord k) = true then 1 else 0) ≤
      ∑ e : E, G.fkCov ξ p q fA (fun ω => if ω e = true then 1 else 0) := by
    have hcov_nn : ∀ e : E, 0 ≤ G.fkCov ξ p q fA (fun ω => if ω e = true then 1 else 0) := fun e =>
      G.fk_fkg ξ hp0.le hp1.le hq hfA_inc fun ω₁ ω₂ hle => by
        by_cases h1 : ω₁ e = true
        · rw [if_pos h1, if_pos (hle e h1)]
        · rw [if_neg h1]; split_ifs <;> norm_num
    calc ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r),
            G.fkCov ξ p q fA (fun ω => if ω (ord k) = true then 1 else 0)
        ≤ ∑ k : Fin m, G.fkCov ξ p q fA (fun ω => if ω (ord k) = true then 1 else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun k => hcov_nn (ord k)
      _ = ∑ e : E, G.fkCov ξ p q fA (fun ω => if ω e = true then 1 else 0) :=
          Equiv.sum_comp ord (fun e => G.fkCov ξ p q fA (fun ω => if ω e = true then 1 else 0))
  set ε_lim : ℝ := 2 * a / cfe
  have hε_pos : 0 < ε_lim := div_pos (by linarith) hcfe_pos
  have hε_lt1 : ε_lim < 1 := ha_small1
  have hlog_inv_pos : 0 < Real.log (1 / ε_lim) := Real.log_pos (by rw [lt_div_iff₀ hε_pos]; linarith)
  have hlog_half : Real.log (1 / a) / 2 ≤ Real.log (1 / ε_lim) := by
    have hε_eq : 1 / ε_lim = cfe / (2 * a) := by dsimp only [ε_lim]; field_simp
    have hle_sqrt : Real.sqrt (1 / a) ≤ cfe / (2 * a) := by
      rw [Real.sqrt_le_left (div_nonneg hcfe_pos.le (by linarith))]
      rw [div_pow, show 1 / a = 4 * a / (2 * a) ^ 2 by field_simp; ring]
      exact div_le_div_of_nonneg_right ha_small3 (by positivity)
    calc Real.log (1 / a) / 2 = Real.log (Real.sqrt (1 / a)) := by
          rw [Real.log_sqrt (div_nonneg zero_le_one ha_pos.le)]
      _ ≤ Real.log (1 / ε_lim) := by
          rw [hε_eq]; exact Real.log_le_log (Real.sqrt_pos.mpr (div_pos one_pos ha_pos)) hle_sqrt
  have hev_all : ∀ᶠ M : ℕ in Filter.atTop,
      (∀ k : Fin m, k.val < r → PF M k ≤ ε_lim) ∧ 1 ≤ M := by
    have h1 : ∀ᶠ M : ℕ in Filter.atTop, 1 ≤ M := Filter.eventually_ge_atTop 1
    have h2 : ∀ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r),
        ∀ᶠ M : ℕ in Filter.atTop, PF M k ≤ ε_lim := by
      intro k hk
      have hkr := (Finset.mem_filter.mp hk).2
      have hlim_lt : G.fkExpect ξ p q (Δk k) < ε_lim := by
        calc G.fkExpect ξ p q (Δk k)
            ≤ G.fkCov ξ p q fA (fun ω => if ω (ord k) = true then 1 else 0) / cfe := hEΔ_le k
          _ ≤ a / cfe := div_le_div_of_nonneg_right (ha_cov k hkr) hcfe_pos.le
          _ < 2 * a / cfe := div_lt_div_of_pos_right (by linarith) hcfe_pos
      exact (hPF_tend k).eventually (Iio_mem_nhds hlim_lt) |>.mono fun _ h => h.le
    have h_ev_fin : ∀ (s : Finset (Fin m)),
        (∀ k ∈ s, ∀ᶠ M : ℕ in Filter.atTop, PF M k ≤ ε_lim) →
        ∀ᶠ M : ℕ in Filter.atTop, ∀ k ∈ s, PF M k ≤ ε_lim := by
      intro s hs; induction s using Finset.induction_on with
      | empty => exact Filter.Eventually.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim
      | @insert a s _ ih =>
        have ha := hs a (Finset.mem_insert_self a s)
        have hrest := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
        exact (ha.and hrest).mono fun M ⟨haM, hrM⟩ k hk => by
          rcases Finset.mem_insert.mp hk with rfl | hmem
          · exact haM
          · exact hrM k hmem
    exact ((h_ev_fin _ h2).and h1).mono fun M ⟨ha, hb⟩ =>
      ⟨fun k hk => ha k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩), hb⟩
  have htal_M : ∀ᶠ M : ℕ in Filter.atTop,
      Cube.expect (fun x => if gM M x = true then (1 : ℝ) else 0) *
        (1 - Cube.expect (fun x => if gM M x = true then (1 : ℝ) else 0)) ≤
      (∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r), PF M k) / 2 *
        (8 * Real.log 3 / Real.log (1 / ε_lim)) := by
    refine hev_all.mono fun M ⟨hPF_le, hM1⟩ => ?_
    have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
    set I_M : ℝ := ∑ i : Fin (m * M), Cube.influence i (gM M)
    set ℓ_M : ℝ := ∑ i : Fin (m * M), 0 -- replaced below via `Finset.sup'`
    have hI_le : I_M ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r), PF M k := by
      dsimp only [I_M]
      calc ∑ i : Fin (m * M), Cube.influence i (gM M)
          = ∑ k : Fin m, ∑ b : Fin M, Cube.influence ⟨k.val * M + b.val, by
              have hk := k.isLt; have hb := b.isLt
              calc k.val * M + b.val < k.val * M + M := Nat.add_lt_add_left hb _
                _ = (k.val + 1) * M := by ring
                _ ≤ m * M := Nat.mul_le_mul_right M hk⟩ (gM M) := by
            let e_mb : Fin m × Fin M ≃ Fin (m * M) :=
              { toFun := fun ⟨k, b⟩ => ⟨k.val * M + b.val, by
                  have hk := k.isLt; have hb := b.isLt
                  calc k.val * M + b.val < k.val * M + M := Nat.add_lt_add_left hb _
                    _ = (k.val + 1) * M := by ring
                    _ ≤ m * M := Nat.mul_le_mul_right M hk⟩
                invFun := fun i => (⟨i.val / M, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm m M))⟩,
                                    ⟨i.val % M, Nat.mod_lt i.val hMpos⟩)
                left_inv := fun ⟨k, b⟩ => by
                  ext1
                  · apply Fin.ext; dsimp only; rw [mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt b.isLt, add_zero]
                  · apply Fin.ext; dsimp only; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
                right_inv := fun i => by apply Fin.ext; dsimp only; rw [mul_comm, Nat.div_add_mod] }
            rw [← Equiv.sum_comp e_mb, Fintype.sum_prod_type]
            rfl
        _ ≤ ∑ k : Fin m, (∑ b : Fin M, ((2 : ℝ) ^ b.val)⁻¹) * PF M k := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_le_sum fun b _ => ?_
            have h := hinf_bound M hMpos ⟨k.val * M + b.val, by
              have hk := k.isLt; have hb := b.isLt
              calc k.val * M + b.val < k.val * M + M := Nat.add_lt_add_left hb _
                _ = (k.val + 1) * M := by ring
                _ ≤ m * M := Nat.mul_le_mul_right M hk⟩
            have hd_eq : (k.val * M + b.val) / M = k.val := by
              rw [mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt b.isLt, add_zero]
            have hm_eq : (k.val * M + b.val) % M = b.val := by
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
            simpa [hd_eq, hm_eq] using h
        _ ≤ ∑ k : Fin m, 2 * PF M k := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hgeo : ∑ b : Fin M, ((2 : ℝ) ^ b.val)⁻¹ ≤ 2 := by
              have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((2 : ℝ) ^ i)⁻¹ = 2 - 2 * ((2 : ℝ) ^ n)⁻¹ := by
                intro n; induction n with
                | zero => simp
                | succ n ihn => rw [Finset.sum_range_succ, ihn, pow_succ]; field_simp; ring
              calc ∑ b : Fin M, ((2 : ℝ) ^ b.val)⁻¹
                  = ∑ i ∈ Finset.range M, ((2 : ℝ) ^ i)⁻¹ :=
                    Fin.sum_univ_eq_sum_range (fun i => ((2 : ℝ) ^ i)⁻¹) M
                _ = 2 - 2 * ((2 : ℝ) ^ M)⁻¹ := hsum M
                _ ≤ 2 := by linarith [show (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ M)⁻¹ by positivity]
            have hPF_nn : 0 ≤ PF M k := div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
            exact mul_le_mul_of_nonneg_right hgeo hPF_nn
        _ = 2 * ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r), PF M k := by
            rw [← Finset.mul_sum]; congr 1; symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro k _ hnk
            exact hPF_zero M k (by have : ¬ k.val < r := fun h => hnk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩); omega)
    have hinf_le_eps : ∀ i : Fin (m * M), Cube.influence i (gM M) ≤ ε_lim := fun i => by
      have h := hinf_bound M hMpos i
      set k : Fin m := ⟨i.val / M, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm m M))⟩
      set b : Fin M := ⟨i.val % M, Nat.mod_lt i.val hMpos⟩
      have h2le : ((2 : ℝ) ^ b.val)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]; exact one_le_pow₀ (by norm_num)
      by_cases hkr : k.val < r
      · calc Cube.influence i (gM M) ≤ ((2 : ℝ) ^ b.val)⁻¹ * PF M k := h
          _ ≤ 1 * ε_lim := mul_le_mul h2le (hPF_le k hkr)
              (div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)) zero_le_one
          _ = ε_lim := one_mul _
      · have h0 : PF M k = 0 := hPF_zero M k (not_lt.mp hkr)
        dsimp only at h
        rw [h0, mul_zero] at h
        exact h.trans hε_pos.le
    have htal := Cube.talagrand_cube (gM M) hε_pos hε_lt1 hinf_le_eps
    dsimp only at htal
    have hsq_M : Cube.expect (fun x : Cube.Space (m * M) => (if gM M x = true then (1 : ℝ) else 0) ^ 2) =
        Cube.expect (fun x : Cube.Space (m * M) => if gM M x = true then (1 : ℝ) else 0) := by
      unfold Cube.expect; congr 1; exact Finset.sum_congr rfl fun x _ => by
        by_cases hx : gM M x = true <;> simp [hx]
    rw [hsq_M] at htal
    have hbound_log : ε_lim ^ ((1 : ℝ) / 4) + 4 * Real.log 3 / Real.log (1 / ε_lim) ≤
        8 * Real.log 3 / Real.log (1 / ε_lim) := by
      have h1 : ε_lim ^ ((1 : ℝ) / 4) ≤ 4 * Real.log 3 / Real.log (1 / ε_lim) := by
        have hε_eq : 1 / ε_lim = cfe / (2 * a) := by dsimp only [ε_lim]; field_simp
        rw [hε_eq]; dsimp only [ε_lim]; exact ha_small2
      calc ε_lim ^ ((1 : ℝ) / 4) + 4 * Real.log 3 / Real.log (1 / ε_lim)
          ≤ 4 * Real.log 3 / Real.log (1 / ε_lim) + 4 * Real.log 3 / Real.log (1 / ε_lim) := by linarith [h1]
        _ = 8 * Real.log 3 / Real.log (1 / ε_lim) := by ring
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r), PF M k :=
      Finset.sum_nonneg fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
    calc Cube.expect (fun x => if gM M x = true then (1 : ℝ) else 0) *
            (1 - Cube.expect (fun x => if gM M x = true then (1 : ℝ) else 0))
        = Cube.expect (fun x => if gM M x = true then (1 : ℝ) else 0) -
            Cube.expect (fun x => if gM M x = true then (1 : ℝ) else 0) ^ 2 := by ring
      _ ≤ (I_M / 4) * (ε_lim ^ ((1 : ℝ) / 4) + 4 * Real.log 3 / Real.log (1 / ε_lim)) := htal
      _ ≤ (I_M / 4) * (8 * Real.log 3 / Real.log (1 / ε_lim)) :=
          mul_le_mul_of_nonneg_left hbound_log (div_nonneg (Finset.sum_nonneg fun i _ =>
            div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)) (by norm_num))
      _ ≤ ((2 * ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r), PF M k) / 4) *
            (8 * Real.log 3 / Real.log (1 / ε_lim)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hI_le (by norm_num))
            (div_nonneg (by positivity) hlog_inv_pos.le)
      _ = (∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r), PF M k) / 2 *
            (8 * Real.log 3 / Real.log (1 / ε_lim)) := by ring
  have hRHS_tend : Filter.Tendsto (fun M : ℕ =>
      (∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r), PF M k) / 2 *
        (8 * Real.log 3 / Real.log (1 / ε_lim)))
      Filter.atTop (nhds ((∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r),
        G.fkExpect ξ p q (Δk k)) / 2 * (8 * Real.log 3 / Real.log (1 / ε_lim)))) :=
    ((tendsto_sum_local _ _ _ fun k _ => hPF_tend k).div_const 2).mul_const _
  have hlim_ineq := le_of_tendsto_of_tendsto hvar_tend hRHS_tend htal_M
  have hsum_Δ : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r), G.fkExpect ξ p q (Δk k) ≤
      (∑ e : E, G.fkCov ξ p q fA (fun ω => if ω e = true then 1 else 0)) / cfe := by
    calc ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r), G.fkExpect ξ p q (Δk k)
        ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r),
            G.fkCov ξ p q fA (fun ω => if ω (ord k) = true then 1 else 0) / cfe :=
          Finset.sum_le_sum fun k _ => hEΔ_le k
      _ = (∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r),
            G.fkCov ξ p q fA (fun ω => if ω (ord k) = true then 1 else 0)) / cfe :=
          (Finset.sum_div _ _ _).symm
      _ ≤ (∑ e : E, G.fkCov ξ p q fA (fun ω => if ω e = true then 1 else 0)) / cfe :=
          div_le_div_of_nonneg_right hpref_sum_le hcfe_pos.le
  have hvar_le : G.fkVar ξ p q fA ≤
      (∑ e : E, G.fkCov ξ p q fA (fun ω => if ω e = true then 1 else 0)) *
        (4 * Real.log 3 / (cfe * Real.log (1 / ε_lim))) := by
    calc G.fkVar ξ p q fA
        ≤ (∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r), G.fkExpect ξ p q (Δk k)) / 2 *
            (8 * Real.log 3 / Real.log (1 / ε_lim)) := hlim_ineq
      _ ≤ ((∑ e : E, G.fkCov ξ p q fA (fun ω => if ω e = true then 1 else 0)) / cfe) / 2 *
            (8 * Real.log 3 / Real.log (1 / ε_lim)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum_Δ (by norm_num))
            (div_nonneg (by positivity) hlog_inv_pos.le)
      _ = (∑ e : E, G.fkCov ξ p q fA (fun ω => if ω e = true then 1 else 0)) *
            (4 * Real.log 3 / (cfe * Real.log (1 / ε_lim))) := by ring
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hvar_le (by positivity : 0 ≤ cfe * Real.log (1 / ε_lim) / (4 * Real.log 3))
  have hsimp : (∑ e : E, G.fkCov ξ p q fA (fun ω => if ω e = true then 1 else 0)) *
        (4 * Real.log 3 / (cfe * Real.log (1 / ε_lim))) *
        (cfe * Real.log (1 / ε_lim) / (4 * Real.log 3)) =
      ∑ e : E, G.fkCov ξ p q fA (fun ω => if ω e = true then 1 else 0) := by
    field_simp [hcfe_pos.ne', hlog_inv_pos.ne', hlog3_pos.ne']
    exact mul_inv_cancel_right₀ hcfe_pos.ne' _
  rw [hsimp] at hmul
  have hvar_nn : 0 ≤ G.fkVar ξ p q fA := by
    unfold fkVar fkCov
    have hsq : G.fkExpect ξ p q (fun ω => fA ω * fA ω) = G.fkExpect ξ p q fA := by
      unfold fkExpect; exact Finset.sum_congr rfl fun ω _ => by dsimp only [fA]; split_ifs <;> ring
    rw [hsq]
    have h0 : 0 ≤ G.fkExpect ξ p q fA := Finset.sum_nonneg fun ω _ =>
      mul_nonneg (G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω) (by dsimp only [fA]; split_ifs <;> norm_num)
    have h1 : G.fkExpect ξ p q fA ≤ 1 := by
      calc G.fkExpect ξ p q fA ≤ ∑ ω : Config E, G.fkProb ξ p q ω * 1 :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (by dsimp only [fA]; split_ifs <;> norm_num) (G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω)
        _ = 1 := by simp [G.sum_fkProb_eq_one ξ hp0.le hp1.le hq0]
    nlinarith
  calc (cfe / (16 * Real.log 3)) * G.fkVar ξ p q fA * Real.log (1 / a)
      ≤ (cfe / (16 * Real.log 3)) * G.fkVar ξ p q fA * (2 * Real.log (1 / ε_lim)) := by
        apply mul_le_mul_of_nonneg_left (by linarith [hlog_half]) (by positivity)
    _ ≤ G.fkVar ξ p q fA * (cfe * Real.log (1 / ε_lim) / (4 * Real.log 3)) := by
        have hL : (cfe / (16 * Real.log 3)) * G.fkVar ξ p q fA * (2 * Real.log (1 / ε_lim)) =
            G.fkVar ξ p q fA * (cfe * Real.log (1 / ε_lim) / (8 * Real.log 3)) := by ring
        rw [hL]
        apply mul_le_mul_of_nonneg_left _ hvar_nn
        have hpos : 0 ≤ cfe * Real.log (1 / ε_lim) / (8 * Real.log 3) := by positivity
        have h2eq : cfe * Real.log (1 / ε_lim) / (4 * Real.log 3) =
            2 * (cfe * Real.log (1 / ε_lim) / (8 * Real.log 3)) := by ring
        linarith
    _ ≤ ∑ e : E, G.fkCov ξ p q fA (fun ω => if ω e = true then 1 else 0) := hmul

/-! ### Level-set average inequality (`\eqref{level}`) -/

set_option maxHeartbeats 400000 in
/-- Exact finite-volume level-set average inequality `\eqref{level}`:
for any finite graph `G` with boundary condition `ξ`, `q ≥ 1`, `p ∈ [p_-, p_+] ⊂ (0, 1)`,
an edge ordering `ord : Fin m ≃ E`, prefix length `r ≤ m`, and an increasing observable
`F : Config E → ℝ` taking values in `[0, 1]` and depending only on the first `r` edges:
if `max_{k < r} cov(F, ω_{ord k}) ≤ b` for sufficiently small `b > 0`
(specifically satisfying the explicit threshold conditions for `a := 2 * b^(1/4)`), then
`∑_{e : E} cov(F, ω_e) ≥ (c_fe / (1024 * log 3)) * log(1 / b) * φ(F = 0) * φ(F = 1)`,
where `c_fe := (p_- / (p_- + q * (1 - p_-))) * (1 - p_+)`. -/
theorem fk_level_set_ineq (G : FinGraph V E) (ξ : Setoid V) {p q pmin pmax : ℝ}
    (hpm0 : 0 < pmin) (hpm_le : pmin ≤ p) (hp_le : p ≤ pmax) (hpx1 : pmax < 1) (hq : 1 ≤ q)
    {m : ℕ} (ord : Fin m ≃ E) {r : ℕ} (hr : r ≤ m)
    {F : Config E → ℝ}
    (hF_inc : IsIncreasing F)
    (hF_bounds : ∀ ω : Config E, 0 ≤ F ω ∧ F ω ≤ 1)
    (hF_pref : ∀ ω₁ ω₂ : Config E, (∀ k : Fin m, k.val < r → ω₁ (ord k) = ω₂ (ord k)) → F ω₁ = F ω₂)
    {b : ℝ} (hb_pos : 0 < b)
    (hb_cov : ∀ k : Fin m, k.val < r →
      G.fkCov ξ p q F (fun ω => if ω (ord k) = true then 1 else 0) ≤ b)
    (hb_le_inv256 : b ≤ (1 : ℝ) / 65536)
    (ha_small1 : 2 * (2 * b ^ ((1 : ℝ) / 4)) / ((pmin / (pmin + q * (1 - pmin))) * (1 - pmax)) < 1)
    (ha_small2 : (2 * (2 * b ^ ((1 : ℝ) / 4)) / ((pmin / (pmin + q * (1 - pmin))) * (1 - pmax))) ^ ((1 : ℝ) / 4) ≤
      4 * Real.log 3 / Real.log (((pmin / (pmin + q * (1 - pmin))) * (1 - pmax)) / (2 * (2 * b ^ ((1 : ℝ) / 4)))))
    (ha_small3 : 4 * (2 * b ^ ((1 : ℝ) / 4)) ≤ ((pmin / (pmin + q * (1 - pmin))) * (1 - pmax)) ^ 2) :
    let cfe := (pmin / (pmin + q * (1 - pmin))) * (1 - pmax)
    (cfe / (1024 * Real.log 3)) * Real.log (1 / b) *
      G.fkEventProb ξ p q (fun ω => F ω = 0) * G.fkEventProb ξ p q (fun ω => F ω = 1) ≤
    ∑ e : E, G.fkCov ξ p q F (fun ω => if ω e = true then 1 else 0) := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le hpm0 hpm_le
  have hp1 : p < 1 := lt_of_le_of_lt hp_le hpx1
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  set cfe : ℝ := (pmin / (pmin + q * (1 - pmin))) * (1 - pmax)
  have hpm_lt1 : pmin < 1 := lt_of_le_of_lt (hpm_le.trans hp_le) hpx1
  have hcfe_pos : 0 < cfe := by
    dsimp only [cfe]
    have h1 : 0 < pmin + q * (1 - pmin) := by nlinarith
    exact mul_pos (div_pos hpm0 h1) (sub_pos.mpr hpx1)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set η : ℝ := Real.sqrt b
  set δ : ℝ := b ^ ((1 : ℝ) / 4)
  set a : ℝ := 2 * δ
  have hη_pos : 0 < η := Real.sqrt_pos.mpr hb_pos
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hb_pos _
  have ha_pos : 0 < a := by linarith
  have hδ_sq : δ ^ 2 = η := by
    dsimp only [δ, η]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]
    norm_num
  have hη_sq : η ^ 2 = b := Real.sq_sqrt hb_pos.le
  have hδ_le : δ ≤ (1 : ℝ) / 16 := by
    have h1 : (1 / 16 : ℝ) ^ (4 : ℝ) = 1 / 65536 := by norm_num
    dsimp only [δ]
    calc b ^ ((1 : ℝ) / 4) ≤ ((1 / 65536 : ℝ)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow hb_pos.le hb_le_inv256 (by norm_num)
      _ = (((1 / 16 : ℝ) ^ (4 : ℝ))) ^ ((1 : ℝ) / 4) := by rw [h1]
      _ = (1 / 16 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 16)]; norm_num
  have hη_le : η ≤ (1 : ℝ) / 16 := by
    have : η = δ * δ := by rw [← sq, hδ_sq]
    nlinarith
  have hη_le_δ : η ≤ δ := by
    have : η = δ * δ := by rw [← sq, hδ_sq]
    nlinarith
  have hb_div_η : b / η = η := by
    rw [← hη_sq]; field_simp
  -- Build a finite sorted partition `P` of `[0, 1]` containing `0, 1/4, 1/2, 1`,
  -- all values of `F`, and all `F(ω) ± η` clipped to `[0, 1]`.
  let clip (x : ℝ) : ℝ := max 0 (min 1 x)
  let S : Finset ℝ :=
    ({0, (1 : ℝ) / 4, (1 : ℝ) / 2, 1} : Finset ℝ) ∪
    (Finset.univ.image F) ∪
    (Finset.univ.image (fun ω => clip (F ω - η))) ∪
    (Finset.univ.image (fun ω => clip (F ω + η)))
  have hS_sub : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hx
    rcases hx with (((rfl | rfl | rfl | rfl) | ⟨ω, rfl⟩) | ⟨ω, rfl⟩) | ⟨ω, rfl⟩
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact hF_bounds ω
    · dsimp only [clip]; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · dsimp only [clip]; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have h0_mem : (0 : ℝ) ∈ S := by simp [S]
  have hq_mem : ((1 : ℝ) / 4) ∈ S := by simp [S]
  have hh_mem : ((1 : ℝ) / 2) ∈ S := by simp [S]
  have h1_mem : (1 : ℝ) ∈ S := by simp [S]
  have hF_mem : ∀ ω : Config E, F ω ∈ S := fun ω => by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    left; left; right; exact ⟨ω, rfl⟩
  have hFm_mem : ∀ ω : Config E, clip (F ω - η) ∈ S := fun ω => by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    left; right; exact ⟨ω, rfl⟩
  have hFp_mem : ∀ ω : Config E, clip (F ω + η) ∈ S := fun ω => by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    right; exact ⟨ω, rfl⟩
  -- Sorted list of elements of `S` (length `L + 1 ≥ 2`).
  let pts : List ℝ := S.sort (· ≤ ·)
  have hpts_nd : pts.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hpts_sorted : pts.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hpts_strict : pts.Pairwise (· < ·) := by
    have h := hpts_sorted.and hpts_nd
    refine h.imp fun {x y} ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
  have hpts_mem_iff : ∀ x, x ∈ pts ↔ x ∈ S := fun x => Finset.mem_sort _
  have hpts_len : 2 ≤ pts.length := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({0, 1} : Finset ℝ).card := by norm_num
      _ ≤ S.card := Finset.card_le_card hsub
      _ = pts.length := (Finset.length_sort _).symm
  let L : ℕ := pts.length - 1
  have hL_pos : 1 ≤ L := by omega
  have hlen_eq : pts.length = L + 1 := by omega
  let pt (i : ℕ) (hi : i ≤ L) : ℝ := pts[i]'(by omega)
  let len (i : Fin L) : ℝ := pt (i.val + 1) i.isLt - pt i.val (Nat.le_of_lt i.isLt)
  let mid (i : Fin L) : ℝ := (pt i.val (Nat.le_of_lt i.isLt) + pt (i.val + 1) i.isLt) / 2
  have hpt_lt : ∀ {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L), i < j → pt i hi < pt j hj := by
    intro i j hi hj hij
    exact List.pairwise_iff_getElem.mp hpts_strict i j (by omega) (by omega) hij
  have hpt_le : ∀ {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L), i ≤ j → pt i hi ≤ pt j hj := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hpt_lt hi hj hlt).le
  have hlen_pos : ∀ i : Fin L, 0 < len i := fun i =>
    sub_pos.mpr (hpt_lt (Nat.le_of_lt i.isLt) i.isLt (Nat.lt_succ_self _))
  have hmid_bounds : ∀ i : Fin L, pt i.val (Nat.le_of_lt i.isLt) < mid i ∧ mid i < pt (i.val + 1) i.isLt := by
    intro i; have := hlen_pos i; dsimp only [mid, len] at *; constructor <;> linarith
  have hpt_zero : pt 0 (Nat.zero_le L) = 0 := by
    have hmem : pt 0 (Nat.zero_le L) ∈ S := (hpts_mem_iff _).mp (List.getElem_mem _)
    have h0ge : 0 ≤ pt 0 (Nat.zero_le L) := (hS_sub _ hmem).1
    have h0_in : (0 : ℝ) ∈ pts := (hpts_mem_iff _).mpr h0_mem
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem h0_in
    have hle := hpt_le (Nat.zero_le L) (show j ≤ L by omega) (Nat.zero_le j)
    have : pt j (by omega) = 0 := hjeq
    linarith
  have hpt_last : pt L le_rfl = 1 := by
    have hmem : pt L le_rfl ∈ S := (hpts_mem_iff _).mp (List.getElem_mem _)
    have h1le : pt L le_rfl ≤ 1 := (hS_sub _ hmem).2
    have h1_in : (1 : ℝ) ∈ pts := (hpts_mem_iff _).mpr h1_mem
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem h1_in
    have hle := hpt_le (show j ≤ L by omega) le_rfl (show j ≤ L by omega)
    have : pt j (by omega) = 1 := hjeq
    linarith
  -- Telescoping helper: `∑_{i < k} len i = pt k - pt 0` for any `k ≤ L`.
  have htele : ∀ (k : ℕ) (hk : k ≤ L),
      (∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < k), len i) = pt k hk := by
    intro k hk; induction k with
    | zero =>
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
      exact hpt_zero.symm
    | succ k ih =>
      have hkL : k < L := hk
      have hfilt : Finset.univ.filter (fun i : Fin L => i.val < k + 1) =
          insert ⟨k, hkL⟩ (Finset.univ.filter (fun i : Fin L => i.val < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; by_cases hlt : i.val < k
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext (show i.val = k by omega))
        · rintro (rfl | hlt)
          · exact Nat.lt_succ_self k
          · exact Nat.lt_succ_of_lt hlt
      rw [hfilt, Finset.sum_insert (by simp), ih (Nat.le_of_lt hkL)]
      dsimp only [len]; ring
  -- Layer-cake identity on `pts`: for any `u ∈ S`, `∑ i, len i * 1_{mid i < u} = u`.
  have hlc_elem : ∀ u ∈ S,
      (∑ i : Fin L, len i * if mid i < u then (1 : ℝ) else 0) = u := by
    intro u hu
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem ((hpts_mem_iff u).mpr hu)
    have hkL : k ≤ L := by omega
    have hptk : pt k hkL = u := hkeq
    have hiff : ∀ i : Fin L, mid i < u ↔ i.val < k := fun i => by
      constructor
      · intro hlt
        by_contra hge
        have h1 : u ≤ pt i.val (Nat.le_of_lt i.isLt) := by
          rw [← hptk]; exact hpt_le hkL (Nat.le_of_lt i.isLt) (not_lt.mp hge)
        linarith [(hmid_bounds i).1]
      · intro hlt
        have h1 : pt (i.val + 1) i.isLt ≤ u := by
          rw [← hptk]; exact hpt_le i.isLt hkL hlt
        linarith [(hmid_bounds i).2]
    have hsum : (∑ i : Fin L, len i * if mid i < u then (1 : ℝ) else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < k), len i := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.val < k
      · rw [if_pos ((hiff i).mpr h), if_pos h, mul_one]
      · rw [if_neg (mt (hiff i).mp h), if_neg h, mul_zero]
    rw [hsum, htele k hkL, hptk]
  -- Interval length helper: for any `u, v ∈ S` with `u ≤ v`, `∑ i, len i * 1_{u < mid i ∧ mid i < v} = v - u`.
  have hlc_interval : ∀ u ∈ S, ∀ v ∈ S, u ≤ v →
      (∑ i : Fin L, len i * if u < mid i ∧ mid i < v then (1 : ℝ) else 0) = v - u := by
    intro u hu v hv huv
    have hpt : ∀ i : Fin L, (if u < mid i ∧ mid i < v then (1 : ℝ) else 0) =
        (if mid i < v then (1 : ℝ) else 0) - (if mid i < u then (1 : ℝ) else 0) := by
      intro i
      have hne_u : mid i ≠ u := by
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem ((hpts_mem_iff u).mpr hu)
        have hptk : pt k (by omega) = u := hkeq
        intro heq
        by_cases h : i.val < k
        · have h1 := hpt_le i.isLt (by omega) h; linarith [(hmid_bounds i).2]
        · have h1 := hpt_le (by omega) (Nat.le_of_lt i.isLt) (not_lt.mp h); linarith [(hmid_bounds i).1]
      by_cases h1 : mid i < u
      · have h2 : mid i < v := lt_of_lt_of_le h1 huv
        have h3 : ¬ (u < mid i) := not_lt.mpr h1.le
        simp [h1, h2, h3]
      · have h3 : u < mid i := lt_of_le_of_ne (not_lt.mp h1) hne_u.symm
        by_cases h2 : mid i < v <;> simp [h1, h2, h3]
    simp_rw [hpt, mul_sub, Finset.sum_sub_distrib, hlc_elem v hv, hlc_elem u hu]
  -- Level indicator `ind t ω = if t < F ω then 1 else 0`.
  let ind (t : ℝ) (ω : Config E) : ℝ := if t < F ω then 1 else 0
  have hind_inc : ∀ t : ℝ, IsIncreasing (ind t) := fun t ω₁ ω₂ hle => by
    dsimp only [ind]
    by_cases h1 : t < F ω₁
    · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 (hF_inc ω₁ ω₂ hle))]
    · rw [if_neg h1]; split_ifs <;> norm_num
  have hcov_nn : ∀ (t : ℝ) (e : E), 0 ≤ G.fkCov ξ p q (ind t) (fun ω => if ω e = true then 1 else 0) :=
    fun t e => G.fk_fkg ξ hp0.le hp1.le hq (hind_inc t) fun ω₁ ω₂ hle => by
      by_cases h1 : ω₁ e = true
      · rw [if_pos h1, if_pos (hle e h1)]
      · rw [if_neg h1]; split_ifs <;> norm_num
  -- Exact covariance layer-cake identity: `∑ i, len i * Cov(ind (mid i), ω_e) = Cov(F, ω_e)`.
  have hcov_lc : ∀ e : E,
      (∑ i : Fin L, len i * G.fkCov ξ p q (ind (mid i)) (fun ω => if ω e = true then 1 else 0)) =
      G.fkCov ξ p q F (fun ω => if ω e = true then 1 else 0) := by
    intro e
    unfold fkCov fkExpect
    have h1 : (∑ i : Fin L, len i * ∑ ω : Config E, G.fkProb ξ p q ω *
          (ind (mid i) ω * if ω e = true then 1 else 0)) =
        ∑ ω : Config E, G.fkProb ξ p q ω * (F ω * if ω e = true then 1 else 0) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hrewrite : (∑ i : Fin L, len i * (G.fkProb ξ p q ω * (ind (mid i) ω * if ω e = true then 1 else 0))) =
          G.fkProb ξ p q ω * ((∑ i : Fin L, len i * ind (mid i) ω) * if ω e = true then 1 else 0) := by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hrewrite, hlc_elem (F ω) (hF_mem ω)]
    have h2 : (∑ i : Fin L, len i * ∑ ω : Config E, G.fkProb ξ p q ω * ind (mid i) ω) =
        ∑ ω : Config E, G.fkProb ξ p q ω * F ω := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hrewrite : (∑ i : Fin L, len i * (G.fkProb ξ p q ω * ind (mid i) ω)) =
          G.fkProb ξ p q ω * (∑ i : Fin L, len i * ind (mid i) ω) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hrewrite, hlc_elem (F ω) (hF_mem ω)]
    simp_rw [mul_sub, Finset.sum_sub_distrib, h1]
    congr 1
    rw [show (∑ i : Fin L, len i * ((∑ ω : Config E, G.fkProb ξ p q ω * ind (mid i) ω) *
          ∑ x : Config E, G.fkProb ξ p q x * if x e = true then 1 else 0)) =
        (∑ i : Fin L, len i * ∑ ω : Config E, G.fkProb ξ p q ω * ind (mid i) ω) *
          ∑ x : Config E, G.fkProb ξ p q x * if x e = true then 1 else 0 by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, h2]
  -- Exact covariance band mass `β(s) = φ(|F - s| ≤ η)`.
  let β (s : ℝ) : ℝ := G.fkEventProb ξ p q (fun ω => |F ω - s| ≤ η)
  have hmid_ne_S : ∀ (i : Fin L), ∀ u ∈ S, mid i ≠ u := fun i u hu heq => by
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem ((hpts_mem_iff u).mpr hu)
    have hptk : pt k (by omega) = u := hkeq
    by_cases h : i.val < k
    · have h1 := hpt_le i.isLt (by omega) h; linarith [(hmid_bounds i).2]
    · have h1 := hpt_le (by omega) (Nat.le_of_lt i.isLt) (not_lt.mp h); linarith [(hmid_bounds i).1]
  -- For any `i` with `mid i ∈ [1/4, 1/2]` and any `k < r`:
  -- `Cov(ind (mid i), ω_k) ≤ b / η + β(mid i) = η + β(mid i)`.
  have hcov_level_le : ∀ (i : Fin L) (k : Fin m),
      (1 : ℝ) / 4 ≤ mid i → mid i ≤ (1 : ℝ) / 2 → k.val < r →
      G.fkCov ξ p q (ind (mid i)) (fun ω => if ω (ord k) = true then 1 else 0) ≤ η + β (mid i) := by
    intro i k hlo hhi hkr
    -- Weight of subinterval `j` inside `[mid i - η, mid i]`.
    let w (j : Fin L) : ℝ := max 0 (min (mid i) (pt (j.val + 1) j.isLt) - max (mid i - η) (pt j.val (Nat.le_of_lt j.isLt)))
    have hw_nn : ∀ j : Fin L, 0 ≤ w j := fun j => le_max_left _ _
    have hw_le_len : ∀ j : Fin L, w j ≤ len j := fun j =>
      max_le (hlen_pos j).le (sub_le_sub (min_le_right _ _) (le_max_right _ _))
    -- Telescoping sum of `w j`: `∑_{j < t} w j = clamp (pt t) - (mid i - η)` where `clamp x = max (mid i - η) (min (mid i) x)`.
    let cl (x : ℝ) : ℝ := max (mid i - η) (min (mid i) x)
    have hw_eq_cl : ∀ j : Fin L, w j = cl (pt (j.val + 1) j.isLt) - cl (pt j.val (Nat.le_of_lt j.isLt)) := by
      intro j; dsimp only [w, cl]
      have hxy := (hpt_lt (Nat.le_of_lt j.isLt) j.isLt (Nat.lt_succ_self _)).le
      have hac : mid i - η ≤ mid i := by linarith
      simp only [max_def, min_def]; split_ifs <;> linarith
    have htele_w : ∀ (t : ℕ) (ht : t ≤ L),
        (∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < t), w j) = cl (pt t ht) - cl (pt 0 (Nat.zero_le L)) := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih =>
        have htL : t < L := ht
        have hfilt : Finset.univ.filter (fun j : Fin L => j.val < t + 1) =
            insert ⟨t, htL⟩ (Finset.univ.filter (fun j : Fin L => j.val < t)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; by_cases hlt : j.val < t
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext (show j.val = t by omega))
          · rintro (rfl | hlt)
            · exact Nat.lt_succ_self t
            · exact Nat.lt_succ_of_lt hlt
        rw [hfilt, Finset.sum_insert (by simp), ih (Nat.le_of_lt htL), hw_eq_cl ⟨t, htL⟩]
        ring
    have hw_sum : ∑ j : Fin L, w j = η := by
      have h := htele_w L le_rfl
      have hfilt : Finset.univ.filter (fun j : Fin L => j.val < L) = Finset.univ :=
        Finset.filter_true_of_mem fun j _ => j.isLt
      rw [hfilt, hpt_last, hpt_zero] at h
      have hcl1 : cl 1 = mid i := by
        dsimp only [cl]
        rw [min_eq_left (by linarith : mid i ≤ 1), max_eq_right (by linarith : mid i - η ≤ mid i)]
      have hcl0 : cl 0 = mid i - η := by
        dsimp only [cl]
        rw [min_eq_right (by linarith : (0 : ℝ) ≤ mid i), max_eq_left (by linarith : (0 : ℝ) ≤ mid i - η)]
      rw [hcl1, hcl0] at h; linarith
    -- Pointwise covariance comparison for every `j` with `0 < w j`:
    have hcov_step : ∀ j : Fin L, 0 < w j →
        G.fkCov ξ p q (ind (mid i)) (fun ω => if ω (ord k) = true then 1 else 0) ≤
        G.fkCov ξ p q (ind (mid j)) (fun ω => if ω (ord k) = true then 1 else 0) + β (mid i) := by
      intro j hwj
      dsimp only [w] at hwj
      have hpos : 0 < min (mid i) (pt (j.val + 1) j.isLt) - max (mid i - η) (pt j.val (Nat.le_of_lt j.isLt)) :=
        (lt_max_iff.mp hwj).resolve_left (lt_irrefl 0)
      have h1 : pt j.val (Nat.le_of_lt j.isLt) < mid i :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le (sub_pos.mp hpos) (min_le_left _ _))
      have h2 : mid i - η < pt (j.val + 1) j.isLt :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le (sub_pos.mp hpos) (min_le_right _ _))
      have hj_le_i : j.val ≤ i.val := by
        by_contra hgt
        have := hpt_le i.isLt (Nat.le_of_lt j.isLt) (show i.val + 1 ≤ j.val by omega)
        linarith [(hmid_bounds i).2]
      have hmid_le : mid j ≤ mid i := by
        rcases eq_or_lt_of_le hj_le_i with heq | hlt
        · have : j = i := Fin.ext heq; rw [this]
        · have := hpt_le j.isLt (Nat.le_of_lt i.isLt) hlt
          linarith [(hmid_bounds j).2, (hmid_bounds i).1]
      have hpt_lo : ∀ ω : Config E, ind (mid i) ω ≤ ind (mid j) ω := fun ω => by
        dsimp only [ind]
        by_cases h : mid i < F ω
        · rw [if_pos h, if_pos (lt_of_le_of_lt hmid_le h)]
        · rw [if_neg h]; split_ifs <;> norm_num
      have hpt_hi : ∀ ω : Config E, ind (mid j) ω ≤ ind (mid i) ω + (if |F ω - mid i| ≤ η then 1 else 0) := fun ω => by
        dsimp only [ind]
        by_cases hj : mid j < F ω
        · rw [if_pos hj]
          by_cases hi : mid i < F ω
          · rw [if_pos hi]; split_ifs <;> norm_num
          · rw [if_neg hi, zero_add]
            have hF_ge : pt (j.val + 1) j.isLt ≤ F ω := by
              obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem ((hpts_mem_iff (F ω)).mpr (hF_mem ω))
              have hptt : pt t (by omega) = F ω := hteq
              have hjt : j.val + 1 ≤ t := by
                by_contra hlt
                have := hpt_le (show t ≤ L by omega) (Nat.le_of_lt j.isLt) (by omega)
                linarith [(hmid_bounds j).1]
              rw [← hptt]; exact hpt_le j.isLt (by omega) hjt
            have habs : |F ω - mid i| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
            rw [if_pos habs]
        · rw [if_neg hj]; positivity
      have hE_mul : G.fkExpect ξ p q (fun ω => ind (mid i) ω * if ω (ord k) = true then 1 else 0) ≤
          G.fkExpect ξ p q (fun ω => ind (mid j) ω * if ω (ord k) = true then 1 else 0) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hpt_lo ω) (by split_ifs <;> norm_num))
          (G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω)
      have hE_hi : G.fkExpect ξ p q (ind (mid j)) ≤ G.fkExpect ξ p q (ind (mid i)) + β (mid i) := by
        have hβ_eq : β (mid i) = G.fkExpect ξ p q (fun ω => if |F ω - mid i| ≤ η then 1 else 0) := by
          unfold β fkEventProb fkExpect
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h : |F ω - mid i| ≤ η <;> simp [h]
        rw [hβ_eq]
        unfold fkExpect; rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun ω _ => by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hpt_hi ω) (G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω)
      have hEk_nn : 0 ≤ G.fkExpect ξ p q (fun ω => if ω (ord k) = true then 1 else 0) := by
        unfold fkExpect
        exact Finset.sum_nonneg fun ω _ => mul_nonneg (G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω)
          (by by_cases h : ω (ord k) = true <;> simp [h])
      have hEk_le1 : G.fkExpect ξ p q (fun ω => if ω (ord k) = true then 1 else 0) ≤ 1 := by
        unfold fkExpect
        calc (∑ ω : Config E, G.fkProb ξ p q ω * if ω (ord k) = true then 1 else 0)
            ≤ ∑ ω : Config E, G.fkProb ξ p q ω * 1 :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
                (by by_cases h : ω (ord k) = true <;> simp [h])
                (G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω)
          _ = 1 := by simp [G.sum_fkProb_eq_one ξ hp0.le hp1.le hq0]
      have hβ_nn : 0 ≤ β (mid i) := Finset.sum_nonneg fun ω _ => by
        by_cases h : |F ω - mid i| ≤ η
        · rw [if_pos h]; exact G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω
        · rw [if_neg h]
      have h_mul_le : (G.fkExpect ξ p q (ind (mid j)) - G.fkExpect ξ p q (ind (mid i))) *
            G.fkExpect ξ p q (fun ω => if ω (ord k) = true then 1 else 0) ≤ β (mid i) := by
        calc (G.fkExpect ξ p q (ind (mid j)) - G.fkExpect ξ p q (ind (mid i))) *
                G.fkExpect ξ p q (fun ω => if ω (ord k) = true then 1 else 0)
            ≤ β (mid i) * G.fkExpect ξ p q (fun ω => if ω (ord k) = true then 1 else 0) :=
              mul_le_mul_of_nonneg_right (by linarith [hE_hi]) hEk_nn
          _ ≤ β (mid i) * 1 := mul_le_mul_of_nonneg_left hEk_le1 hβ_nn
          _ = β (mid i) := mul_one _
      unfold fkCov
      linarith [hE_mul, h_mul_le]
    -- Multiply `hcov_step` by `w j`, sum over `j`, and divide by `η = ∑ w j`!
    have havg : η * G.fkCov ξ p q (ind (mid i)) (fun ω => if ω (ord k) = true then 1 else 0) ≤
        G.fkCov ξ p q F (fun ω => if ω (ord k) = true then 1 else 0) + η * β (mid i) := by
      calc η * G.fkCov ξ p q (ind (mid i)) (fun ω => if ω (ord k) = true then 1 else 0)
          = ∑ j : Fin L, w j * G.fkCov ξ p q (ind (mid i)) (fun ω => if ω (ord k) = true then 1 else 0) := by
            rw [← Finset.sum_mul, hw_sum]
        _ ≤ ∑ j : Fin L, w j * (G.fkCov ξ p q (ind (mid j)) (fun ω => if ω (ord k) = true then 1 else 0) + β (mid i)) :=
            Finset.sum_le_sum fun j _ => by
              rcases eq_or_lt_of_le (hw_nn j) with h0 | hpos
              · rw [← h0, zero_mul, zero_mul]
              · exact mul_le_mul_of_nonneg_left (hcov_step j hpos) (hw_nn j)
        _ = (∑ j : Fin L, w j * G.fkCov ξ p q (ind (mid j)) (fun ω => if ω (ord k) = true then 1 else 0)) +
            η * β (mid i) := by
            rw [Finset.sum_congr rfl fun j _ => mul_add _ _ _, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum]
        _ ≤ (∑ j : Fin L, len j * G.fkCov ξ p q (ind (mid j)) (fun ω => if ω (ord k) = true then 1 else 0)) +
            η * β (mid i) :=
            add_le_add (Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hw_le_len j) (hcov_nn (mid j) (ord k))) le_rfl
        _ = G.fkCov ξ p q F (fun ω => if ω (ord k) = true then 1 else 0) + η * β (mid i) := by
            rw [hcov_lc (ord k)]
    have havg' : η * G.fkCov ξ p q (ind (mid i)) (fun ω => if ω (ord k) = true then 1 else 0) ≤
        η * (η + β (mid i)) := by
      have h1 := havg.trans (add_le_add (hb_cov k hkr) le_rfl)
      rw [← hη_sq] at h1; linarith
    exact le_of_mul_le_mul_left havg' hη_pos
  -- Fubini / band mass integral bound: `∑ i, len i * β (mid i) ≤ 2 * η`.
  have hband_sum : ∑ i : Fin L, len i * β (mid i) ≤ 2 * η := by
    have hpt_band : ∀ ω : Config E,
        (∑ i : Fin L, len i * if |F ω - mid i| ≤ η then (1 : ℝ) else 0) ≤ 2 * η := by
      intro ω
      have hsub : ∀ i : Fin L, |F ω - mid i| ≤ η →
          clip (F ω - η) < mid i ∧ mid i < clip (F ω + η) := fun i hi => by
        have habs := abs_le.mp hi
        have hm0 : 0 < mid i := lt_of_le_of_lt (hS_sub _ ((hpts_mem_iff _).mp (List.getElem_mem _))).1 (hmid_bounds i).1
        have hm1 : mid i < 1 := lt_of_lt_of_le (hmid_bounds i).2 (hS_sub _ ((hpts_mem_iff _).mp (List.getElem_mem _))).2
        have hlo : clip (F ω - η) ≤ mid i := max_le hm0.le (min_le_of_right_le (by linarith))
        have hhi : mid i ≤ clip (F ω + η) := le_max_of_le_right (le_min hm1.le (by linarith))
        exact ⟨lt_of_le_of_ne hlo (hmid_ne_S i _ (hFm_mem ω)).symm,
               lt_of_le_of_ne hhi (hmid_ne_S i _ (hFp_mem ω))⟩
      have hcl_le : clip (F ω - η) ≤ clip (F ω + η) :=
        max_le_max_left 0 (min_le_min_left 1 (by linarith))
      have hcl_diff : clip (F ω + η) - clip (F ω - η) ≤ 2 * η := by
        dsimp only [clip]
        have hF0 := (hF_bounds ω).1
        have hF1 := (hF_bounds ω).2
        have h1 : max 0 (min 1 (F ω + η)) ≤ F ω + η := max_le (by linarith) (min_le_right _ _)
        have h2 : F ω - η ≤ max 0 (min 1 (F ω - η)) := le_max_of_le_right (le_min (by linarith) le_rfl)
        linarith
      calc (∑ i : Fin L, len i * if |F ω - mid i| ≤ η then (1 : ℝ) else 0)
          ≤ ∑ i : Fin L, len i * if clip (F ω - η) < mid i ∧ mid i < clip (F ω + η) then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (by
                by_cases h : |F ω - mid i| ≤ η
                · rw [if_pos h, if_pos (hsub i h)]
                · rw [if_neg h]; split_ifs <;> norm_num)
              (hlen_pos i).le
        _ = clip (F ω + η) - clip (F ω - η) :=
            hlc_interval _ (hFm_mem ω) _ (hFp_mem ω) hcl_le
        _ ≤ 2 * η := hcl_diff
    calc ∑ i : Fin L, len i * β (mid i)
        = ∑ ω : Config E, G.fkProb ξ p q ω *
            ∑ i : Fin L, len i * if |F ω - mid i| ≤ η then (1 : ℝ) else 0 := by
          unfold β fkEventProb
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
      _ ≤ ∑ ω : Config E, G.fkProb ξ p q ω * (2 * η) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt_band ω)
            (G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω)
      _ = 2 * η := by rw [← Finset.sum_mul, G.sum_fkProb_eq_one ξ hp0.le hp1.le hq0, one_mul]
  -- Partition `(1/4, 1/2)` into good (`β ≤ δ`) and bad (`β > δ`) subintervals.
  let Iwin : Finset (Fin L) := Finset.univ.filter (fun i => (1 : ℝ) / 4 < mid i ∧ mid i < (1 : ℝ) / 2)
  let Igood : Finset (Fin L) := Iwin.filter (fun i => β (mid i) ≤ δ)
  let Ibad : Finset (Fin L) := Iwin.filter (fun i => ¬ β (mid i) ≤ δ)
  have hIwin_len : ∑ i ∈ Iwin, len i = (1 : ℝ) / 4 := by
    have h := hlc_interval ((1 : ℝ) / 4) hq_mem ((1 : ℝ) / 2) hh_mem (by norm_num)
    have heq : (∑ i : Fin L, len i * if (1 : ℝ) / 4 < mid i ∧ mid i < (1 : ℝ) / 2 then (1 : ℝ) else 0) =
        ∑ i ∈ Iwin, len i := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [← heq, h]; norm_num
  have hIbad_len : ∑ i ∈ Ibad, len i ≤ (1 : ℝ) / 8 := by
    have hmk : δ * ∑ i ∈ Ibad, len i ≤ 2 * η := by
      calc δ * ∑ i ∈ Ibad, len i
          = ∑ i ∈ Ibad, len i * δ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ ≤ ∑ i ∈ Ibad, len i * β (mid i) := Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (le_of_not_ge (Finset.mem_filter.mp hi).2) (hlen_pos i).le
        _ ≤ ∑ i : Fin L, len i * β (mid i) :=
            Finset.sum_le_univ_sum_of_nonneg fun i =>
              mul_nonneg (hlen_pos i).le (Finset.sum_nonneg fun ω _ => by
                split_ifs
                · exact G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω
                · exact le_rfl)
        _ ≤ 2 * η := hband_sum
    have hle : ∑ i ∈ Ibad, len i ≤ 2 * δ := by
      have : η = δ * δ := by rw [← sq, hδ_sq]
      nlinarith
    linarith [hδ_le]
  have hIgood_len : (1 : ℝ) / 8 ≤ ∑ i ∈ Igood, len i := by
    have hpart : ∑ i ∈ Igood, len i + ∑ i ∈ Ibad, len i = ∑ i ∈ Iwin, len i :=
      Finset.sum_filter_add_sum_filter_not Iwin (fun i => β (mid i) ≤ δ) len
    linarith [hIwin_len, hIbad_len]
  -- Lower bound `log(1 / a) ≥ log(1 / b) / 8` from `b ≤ 1 / 65536`.
  have hlog_a : Real.log (1 / b) / 8 ≤ Real.log (1 / a) := by
    have h2le : (2 : ℝ) ≤ (1 / b) ^ ((1 : ℝ) / 8) := by
      have h1 : (256 : ℝ) ≤ 1 / b := by
        rw [le_div_iff₀ hb_pos]; linarith [hb_le_inv256]
      calc (2 : ℝ) = ((256 : ℝ)) ^ ((1 : ℝ) / 8) := by
            have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by norm_num
            rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        _ ≤ (1 / b) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
    have hle_a : (1 / b) ^ ((1 : ℝ) / 8) ≤ 1 / a := by
      have hprod : a * (1 / b) ^ ((1 : ℝ) / 8) ≤ 1 := by
        have h1 : (1 / b) ^ ((1 : ℝ) / 8) = b ^ (-(1 : ℝ) / 8) := by
          rw [one_div, Real.inv_rpow hb_pos.le, ← Real.rpow_neg hb_pos.le]; congr 1; ring
        have h2 : δ * (1 / b) ^ ((1 : ℝ) / 8) = b ^ ((1 : ℝ) / 8) := by
          dsimp only [δ]; rw [h1, ← Real.rpow_add hb_pos]; congr 1; ring
        have h3 : 2 * b ^ ((1 : ℝ) / 8) ≤ 1 := by
          have : b ^ ((1 : ℝ) / 8) = ((1 / b) ^ ((1 : ℝ) / 8))⁻¹ := by
            rw [h1, ← Real.rpow_neg hb_pos.le]; congr 1; ring
          rw [this]; rw [show 2 * ((1 / b) ^ ((1 : ℝ) / 8))⁻¹ = 2 / (1 / b) ^ ((1 : ℝ) / 8) by ring]
          rw [div_le_one (by positivity)]; exact h2le
        dsimp only [a]; linarith [h2, h3]
      rw [le_div_iff₀ ha_pos]; linarith
    have h1b_pos : 0 < 1 / b := div_pos one_pos hb_pos
    calc Real.log (1 / b) / 8 = Real.log ((1 / b) ^ ((1 : ℝ) / 8)) := by
          rw [Real.log_rpow h1b_pos]; ring
      _ ≤ Real.log (1 / a) := Real.log_le_log (Real.rpow_pos_of_pos h1b_pos _) hle_a
  -- Apply `fk_sharp_threshold` on every `i ∈ Igood` and sum!
  have hgood_bound : ∀ i ∈ Igood,
      (cfe / (128 * Real.log 3)) * Real.log (1 / b) *
        G.fkEventProb ξ p q (fun ω => F ω = 0) * G.fkEventProb ξ p q (fun ω => F ω = 1) ≤
      ∑ e : E, G.fkCov ξ p q (ind (mid i)) (fun ω => if ω e = true then 1 else 0) := by
    intro i hi
    have hwin := (Finset.mem_filter.mp hi).1
    have hβ_le : β (mid i) ≤ δ := (Finset.mem_filter.mp hi).2
    have hlo : (1 : ℝ) / 4 < mid i := (Finset.mem_filter.mp hwin).2.1
    have hhi : mid i < (1 : ℝ) / 2 := (Finset.mem_filter.mp hwin).2.2
    let Ai : Config E → Bool := fun ω => decide (mid i < F ω)
    have hAi_inc : ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → Ai ω₁ = true → Ai ω₂ = true := fun ω₁ ω₂ hle h1 => by
      dsimp only [Ai] at h1 ⊢
      exact decide_eq_true (lt_of_lt_of_le (of_decide_eq_true h1) (hF_inc ω₁ ω₂ hle))
    have hAi_pref : ∀ ω₁ ω₂ : Config E, (∀ k : Fin m, k.val < r → ω₁ (ord k) = ω₂ (ord k)) → Ai ω₁ = Ai ω₂ :=
      fun ω₁ ω₂ heq => by dsimp only [Ai]; rw [hF_pref ω₁ ω₂ heq]
    have hAi_eq : (fun ω => if Ai ω = true then (1 : ℝ) else 0) = ind (mid i) := by
      funext ω; dsimp only [Ai, ind]; by_cases h : mid i < F ω <;> simp [h]
    have ha_cov_i : ∀ k : Fin m, k.val < r →
        G.fkCov ξ p q (fun ω => if Ai ω = true then 1 else 0) (fun ω => if ω (ord k) = true then 1 else 0) ≤ a :=
      fun k hkr => by
        rw [hAi_eq]
        calc G.fkCov ξ p q (ind (mid i)) (fun ω => if ω (ord k) = true then 1 else 0)
            ≤ η + β (mid i) := hcov_level_le i k hlo.le hhi.le hkr
          _ ≤ δ + δ := add_le_add hη_le_δ hβ_le
          _ = a := by dsimp only [a]; ring
    have hst := G.fk_sharp_threshold ξ hpm0 hpm_le hp_le hpx1 hq ord hr hAi_inc hAi_pref ha_pos ha_cov_i
      ha_small1 ha_small2 ha_small3
    rw [hAi_eq] at hst
    have hvar_ge : G.fkEventProb ξ p q (fun ω => F ω = 0) * G.fkEventProb ξ p q (fun ω => F ω = 1) ≤
        G.fkVar ξ p q (ind (mid i)) := by
      have hsq : G.fkExpect ξ p q (fun ω => ind (mid i) ω * ind (mid i) ω) =
          G.fkExpect ξ p q (ind (mid i)) := by
        unfold fkExpect; exact Finset.sum_congr rfl fun ω _ => by dsimp only [ind]; split_ifs <;> ring
      have hvar_eq : G.fkVar ξ p q (ind (mid i)) =
          G.fkExpect ξ p q (ind (mid i)) * (1 - G.fkExpect ξ p q (ind (mid i))) := by
        unfold fkVar fkCov; rw [hsq]; ring
      rw [hvar_eq]
      have hP1 : G.fkEventProb ξ p q (fun ω => F ω = 1) ≤ G.fkExpect ξ p q (ind (mid i)) := by
        unfold fkEventProb fkExpect
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases h1 : F ω = 1
        · rw [if_pos h1]; dsimp only [ind]; rw [if_pos (by linarith), mul_one]
        · rw [if_neg h1]; exact mul_nonneg (G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω) (by dsimp only [ind]; split_ifs <;> norm_num)
      have hP0 : G.fkEventProb ξ p q (fun ω => F ω = 0) ≤ 1 - G.fkExpect ξ p q (ind (mid i)) := by
        have h1_eq : 1 - G.fkExpect ξ p q (ind (mid i)) =
            G.fkExpect ξ p q (fun ω => 1 - ind (mid i) ω) := by
          unfold fkExpect; simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, G.sum_fkProb_eq_one ξ hp0.le hp1.le hq0]
        rw [h1_eq]; unfold fkEventProb fkExpect
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases h0 : F ω = 0
        · rw [if_pos h0]; dsimp only [ind]; rw [if_neg (by linarith), sub_zero, mul_one]
        · rw [if_neg h0]; exact mul_nonneg (G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω) (by dsimp only [ind]; split_ifs <;> norm_num)
      have hP0_nn : 0 ≤ G.fkEventProb ξ p q (fun ω => F ω = 0) :=
        Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω; exact le_rfl]
      have hP1_nn : 0 ≤ G.fkEventProb ξ p q (fun ω => F ω = 1) :=
        Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω; exact le_rfl]
      calc G.fkEventProb ξ p q (fun ω => F ω = 0) * G.fkEventProb ξ p q (fun ω => F ω = 1)
          = G.fkEventProb ξ p q (fun ω => F ω = 1) * G.fkEventProb ξ p q (fun ω => F ω = 0) := mul_comm _ _
        _ ≤ G.fkExpect ξ p q (ind (mid i)) * (1 - G.fkExpect ξ p q (ind (mid i))) :=
            mul_le_mul hP1 hP0 hP0_nn (hP1_nn.trans hP1)
    have hlog1b_nn : 0 ≤ Real.log (1 / b) := Real.log_nonneg (by rw [le_div_iff₀ hb_pos]; linarith [hb_le_inv256])
    have hP_nn : 0 ≤ G.fkEventProb ξ p q (fun ω => F ω = 0) * G.fkEventProb ξ p q (fun ω => F ω = 1) :=
      mul_nonneg
        (Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω; exact le_rfl])
        (Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω; exact le_rfl])
    calc (cfe / (128 * Real.log 3)) * Real.log (1 / b) *
            G.fkEventProb ξ p q (fun ω => F ω = 0) * G.fkEventProb ξ p q (fun ω => F ω = 1)
        = (cfe / (16 * Real.log 3)) *
            (G.fkEventProb ξ p q (fun ω => F ω = 0) * G.fkEventProb ξ p q (fun ω => F ω = 1)) *
            (Real.log (1 / b) / 8) := by ring
      _ ≤ (cfe / (16 * Real.log 3)) * G.fkVar ξ p q (ind (mid i)) * Real.log (1 / a) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hvar_ge (by positivity))
            hlog_a (by positivity)
            (mul_nonneg (by positivity) (hP_nn.trans hvar_ge))
      _ ≤ ∑ e : E, G.fkCov ξ p q (ind (mid i)) (fun ω => if ω e = true then 1 else 0) := hst
  -- Integrate over `i ∈ Igood` and use `∑_{i ∈ Igood} len i ≥ 1/8`.
  have hlog1b_nn : 0 ≤ Real.log (1 / b) := Real.log_nonneg (by rw [le_div_iff₀ hb_pos]; linarith [hb_le_inv256])
  have hP0_nn : 0 ≤ G.fkEventProb ξ p q (fun ω => F ω = 0) :=
    Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω; exact le_rfl]
  have hP1_nn : 0 ≤ G.fkEventProb ξ p q (fun ω => F ω = 1) :=
    Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact G.fkProb_nonneg ξ hp0.le hp1.le hq0 ω; exact le_rfl]
  set target := (cfe / (128 * Real.log 3)) * Real.log (1 / b) *
      G.fkEventProb ξ p q (fun ω => F ω = 0) * G.fkEventProb ξ p q (fun ω => F ω = 1)
  have htarget_nn : 0 ≤ target := by dsimp only [target]; positivity
  calc (cfe / (1024 * Real.log 3)) * Real.log (1 / b) *
          G.fkEventProb ξ p q (fun ω => F ω = 0) * G.fkEventProb ξ p q (fun ω => F ω = 1)
      = ((1 : ℝ) / 8) * target := by dsimp only [target]; ring
    _ ≤ (∑ i ∈ Igood, len i) * target := mul_le_mul_of_nonneg_right hIgood_len htarget_nn
    _ = ∑ i ∈ Igood, len i * target := Finset.sum_mul _ _ _
    _ ≤ ∑ i ∈ Igood, len i * ∑ e : E, G.fkCov ξ p q (ind (mid i)) (fun ω => if ω e = true then 1 else 0) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hgood_bound i hi) (hlen_pos i).le
    _ ≤ ∑ i : Fin L, len i * ∑ e : E, G.fkCov ξ p q (ind (mid i)) (fun ω => if ω e = true then 1 else 0) :=
        Finset.sum_le_univ_sum_of_nonneg fun i =>
          mul_nonneg (hlen_pos i).le (Finset.sum_nonneg fun e _ => hcov_nn (mid i) e)
    _ = ∑ e : E, ∑ i : Fin L, len i * G.fkCov ξ p q (ind (mid i)) (fun ω => if ω e = true then 1 else 0) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ e : E, G.fkCov ξ p q F (fun ω => if ω e = true then 1 else 0) :=
        Finset.sum_congr rfl fun e _ => hcov_lc e

end FkSlab.FinGraph