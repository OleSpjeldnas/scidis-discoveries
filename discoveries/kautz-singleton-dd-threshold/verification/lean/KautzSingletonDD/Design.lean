import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset

namespace KautzSingletonDD

/-! ## Generic non-adaptive group testing and the DD decoder -/
section Generic
variable {Item Test : Type*}

/-- `x` is a possible defective: every test containing `x` contains a defective. -/
def PD (mem : Test → Item → Prop) (S : Set Item) (x : Item) : Prop :=
  ∀ t, mem t x → ∃ s ∈ S, mem t s

/-- DD declares `x` defective iff `x` is PD and some test containing `x` has no other PD. -/
def DDdeclared (mem : Test → Item → Prop) (S : Set Item) (x : Item) : Prop :=
  PD mem S x ∧ ∃ t, mem t x ∧ ∀ y, mem t y → PD mem S y → y = x

theorem defective_isPD (mem : Test → Item → Prop) (S : Set Item) {x : Item} (hx : x ∈ S) :
    PD mem S x := fun _ ht => ⟨x, hx, ht⟩

theorem dd_sound (mem : Test → Item → Prop) (S : Set Item) {x : Item}
    (hx : DDdeclared mem S x) : x ∈ S := by
  obtain ⟨hPD, t, ht, huniq⟩ := hx
  obtain ⟨s, hs, hst⟩ := hPD t ht
  have := huniq s hst (defective_isPD mem S hs)
  exact this ▸ hs

theorem dd_masking (mem : Test → Item → Prop) (S : Set Item) {i : Item} (hi : i ∈ S)
    (hund : ¬ DDdeclared mem S i) (t : Test) (ht : mem t i)
    (hpriv : ∀ s ∈ S, mem t s → s = i) :
    ∃ g, g ∉ S ∧ mem t g ∧ PD mem S g := by
  by_contra h
  push Not at h
  apply hund
  refine ⟨defective_isPD mem S hi, t, ht, fun y hy hPD => ?_⟩
  by_cases hyS : y ∈ S
  · exact hpriv y hyS hy
  · exact absurd hPD (h y hyS hy)
end Generic

/-! ## Kautz–Singleton: items are coefficient vectors of polynomials of degree < k -/
section KS
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m : ℕ}

/-- Evaluation of the polynomial `∑ i, c i * x^i` (degree < k). -/
def ev (c : Fin k → F) (x : F) : F := ∑ i : Fin k, c i * x ^ (i : ℕ)

/-- Kautz–Singleton membership: item `c` is in test `(j, v)` iff `ev c (a j) = v`. -/
def ksMem (a : Fin m → F) (t : Fin m × F) (c : Fin k → F) : Prop := ev c (a t.1) = t.2

omit [Fintype F] [DecidableEq F] in
lemma ev_add (c d : Fin k → F) (x : F) : ev (c + d) x = ev c x + ev d x := by
  simp [ev, add_mul, Finset.sum_add_distrib]

omit [Fintype F] [DecidableEq F] in
lemma ev_sub (c d : Fin k → F) (x : F) : ev (c - d) x = ev c x - ev d x := by
  simp [ev, sub_mul, Finset.sum_sub_distrib]

/-- The polynomial with coefficient vector `c`. -/
noncomputable def toPoly (c : Fin k → F) : Polynomial F :=
  ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

omit [Fintype F] [DecidableEq F] in
lemma toPoly_eval (c : Fin k → F) (x : F) : (toPoly c).eval x = ev c x := by
  simp [toPoly, ev, Polynomial.eval_finsetSum]

omit [Fintype F] [DecidableEq F] in
lemma toPoly_degree (c : Fin k → F) : (toPoly c).degree < k := Polynomial.degree_sum_fin_lt c

omit [Fintype F] [DecidableEq F] in
lemma toPoly_coeff (c : Fin k → F) (i : Fin k) : (toPoly c).coeff i = c i := by
  simp only [toPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Fin.val_inj, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

lemma toPoly_coeff_of_le (c : Fin k → F) {n : ℕ} (hn : k ≤ n) : (toPoly c).coeff n = 0 :=
  Polynomial.coeff_eq_zero_of_degree_lt
    (lt_of_lt_of_le (toPoly_degree c) (by exact_mod_cast hn))

/-- (F3) Two distinct items agree on at most `k - 1` evaluation points. -/
theorem ks_agree_card_le (a : Fin m → F) (ha : Function.Injective a) {f g : Fin k → F}
    (hfg : f ≠ g) :
    (univ.filter (fun j => ev f (a j) = ev g (a j))).card ≤ k - 1 := by
  by_contra hlt
  push Not at hlt
  set A := univ.filter (fun j => ev f (a j) = ev g (a j)) with hA
  have hk : k ≤ A.card := by omega
  have hP : toPoly (f - g) = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (A.image a)
    · rw [Finset.card_image_of_injective _ ha]
      exact lt_of_lt_of_le (toPoly_degree _) (by exact_mod_cast hk)
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [toPoly_eval, ev_sub, sub_eq_zero]
      exact (Finset.mem_filter.mp hj).2
  apply hfg
  funext i
  have h := toPoly_coeff (f - g) i
  rw [hP, Polynomial.coeff_zero, Pi.sub_apply] at h
  exact sub_eq_zero.mp h.symm

lemma exists_interp (a : Fin m → F) (ha : Function.Injective a) (J : Finset (Fin m))
    (hJ : J.card ≤ k) (v : Fin m → F) :
    ∃ c : Fin k → F, ∀ j ∈ J, ev c (a j) = v j := by
  set P := Lagrange.interpolate J a v with hP
  have hinj : Set.InjOn a J := ha.injOn
  have hdeg : P.degree < k :=
    lt_of_lt_of_le (Lagrange.degree_interpolate_lt v hinj) (by exact_mod_cast hJ)
  refine ⟨fun i => P.coeff i, fun j hj => ?_⟩
  have h1 : P.eval (a j) = v j := Lagrange.eval_interpolate_at_node v hinj hj
  have hPc : P = toPoly (fun i : Fin k => P.coeff i) := by
    ext n
    by_cases hn : n < k
    · exact (toPoly_coeff (fun i : Fin k => P.coeff i) ⟨n, hn⟩).symm
    · push Not at hn
      rw [toPoly_coeff_of_le _ hn]
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hdeg (by exact_mod_cast hn))
  rw [← h1, ← toPoly_eval, ← hPc]

/-- (F4) k-wise uniformity: prescribing values at `|J| ≤ k` distinct points leaves exactly
`q^(k - |J|)` items. -/
theorem ks_interp_card (a : Fin m → F) (ha : Function.Injective a) (J : Finset (Fin m))
    (hJ : J.card ≤ k) (v : Fin m → F) :
    (univ.filter (fun c : Fin k → F => ∀ j ∈ J, ev c (a j) = v j)).card
      = Fintype.card F ^ (k - J.card) := by
  let R : (Fin k → F) → (J → F) := fun c j => ev c (a j)
  have surj : ∀ b : J → F, ∃ c, R c = b := by
    intro b
    obtain ⟨c, hc⟩ := exists_interp a ha J hJ (fun j => if h : j ∈ J then b ⟨j, h⟩ else 0)
    refine ⟨c, funext fun j => ?_⟩
    simp [R, hc j j.2]
  have hfib : ∀ b b' : J → F,
      (univ.filter (fun c => R c = b)).card = (univ.filter (fun c => R c = b')).card := by
    intro b b'
    obtain ⟨x0, hx0⟩ := surj b
    obtain ⟨x1, hx1⟩ := surj b'
    have hR : ∀ c y z, R (c - y + z) = R c - R y + R z := by
      intro c y z; funext j; simp [R, ev_add, ev_sub]
    apply Finset.card_nbij' (fun c => c - x0 + x1) (fun c => c - x1 + x0)
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
      rw [hR, hc, hx0, hx1]; simp
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
      rw [hR, hc, hx0, hx1]; simp
    · intro c _; simp
    · intro c _; simp
  set b0 : J → F := fun j => v j
  have htarget : (univ.filter (fun c : Fin k → F => ∀ j ∈ J, ev c (a j) = v j))
      = univ.filter (fun c => R c = b0) := by
    ext c; simp [R, b0, funext_iff]
  rw [htarget]
  set N := (univ.filter (fun c => R c = b0)).card
  have htot : (univ : Finset (Fin k → F)).card
      = ∑ b ∈ (univ : Finset (J → F)), (univ.filter (fun c => R c = b)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.mpr (mem_univ _))
  rw [Finset.sum_congr rfl (fun b _ => hfib b b0)] at htot
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, smul_eq_mul] at htot
  have hsplit : Fintype.card F ^ k = Fintype.card F ^ J.card * Fintype.card F ^ (k - J.card) := by
    rw [← pow_add, Nat.add_sub_cancel' hJ]
  rw [hsplit] at htot
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos Fintype.card_pos _) htot).symm

/-- (F5) An item `s` outside `G` lies in at most `(k-1)|G|` of the tests `(j, ev g (a j))`, `g ∈ G`. -/
theorem ks_cover_count_le (a : Fin m → F) (ha : Function.Injective a)
    (G : Finset (Fin k → F)) {s : Fin k → F} (hs : s ∉ G) :
    ((univ ×ˢ G).filter (fun p : Fin m × (Fin k → F) => ev s (a p.1) = ev p.2 (a p.1))).card
      ≤ (k - 1) * G.card := by
  rw [Finset.card_filter, Finset.sum_product_right]
  calc ∑ g ∈ G, ∑ j : Fin m, (if ev s (a j) = ev g (a j) then 1 else 0)
      = ∑ g ∈ G, (univ.filter (fun j => ev s (a j) = ev g (a j))).card := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.card_filter]
    _ ≤ ∑ _g ∈ G, (k - 1) :=
        Finset.sum_le_sum fun g hg => ks_agree_card_le a ha (fun h => hs (h ▸ hg))
    _ = (k - 1) * G.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- DD error decomposition (events E1/E2 of the blueprint): an undeclared defective `i`
either has fewer than `U0` private coordinates, or there is a set `Q` of exactly `U0`
coordinates each masked by a non-defective possible defective agreeing with `i` there. -/
theorem ks_dd_error_cases (a : Fin m → F) (S : Set (Fin k → F)) (U0 : ℕ) {i : Fin k → F}
    (hi : i ∈ S) (hund : ¬ DDdeclared (ksMem a) S i) :
    (univ.filter (fun j => ∀ s ∈ S, ev s (a j) = ev i (a j) → s = i)).card < U0 ∨
    ∃ Q : Finset (Fin m), Q.card = U0 ∧
      ∀ j ∈ Q, ∃ g, g ∉ S ∧ PD (ksMem a) S g ∧ ev g (a j) = ev i (a j) := by
  by_cases hlt : (univ.filter (fun j => ∀ s ∈ S, ev s (a j) = ev i (a j) → s = i)).card < U0
  · exact Or.inl hlt
  · right
    push Not at hlt
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hlt
    refine ⟨Q, hQcard, fun j hj => ?_⟩
    have hpriv := (Finset.mem_filter.mp (hQsub hj)).2
    obtain ⟨g, hgS, hgmem, hgPD⟩ :=
      dd_masking (ksMem a) S hi hund (j, ev i (a j)) rfl hpriv
    exact ⟨g, hgS, hgPD, hgmem⟩

/-- (F2+F3) A single non-defective masks at most `k-1` coordinates of a defective `i`. -/
theorem ks_single_masker_le (a : Fin m → F) (ha : Function.Injective a) (S : Set (Fin k → F))
    {i g : Fin k → F} (hi : i ∈ S) (hg : g ∉ S) :
    (univ.filter (fun j => ev g (a j) = ev i (a j))).card ≤ k - 1 :=
  ks_agree_card_le a ha (fun h => hg (h ▸ hi))

end KS

/-! ## Exponent bookkeeping for the E2 union bound -/
/-- If `q^k p^m ≤ q^(1-γ)` (with `q ≥ 1`, `0 ≤ γ ≤ 1`, `r ≤ U0`) then
`(q^k p^m)^r · q^(-U0) ≤ q^(-γ U0)`. -/
theorem e2_exponent (q p γ : ℝ) (k m r U0 : ℕ) (hq : 1 ≤ q) (hp : 0 ≤ p) (hγ1 : γ ≤ 1)
    (hrU : r ≤ U0) (hkey : q ^ k * p ^ m ≤ q ^ (1 - γ)) :
    (q ^ k * p ^ m) ^ r * q ^ (-(U0 : ℝ)) ≤ q ^ (-(γ * U0)) := by
  have hq0 : 0 ≤ q := by linarith
  have hqpos : 0 < q := by linarith
  have hx0 : 0 ≤ q ^ k * p ^ m := mul_nonneg (pow_nonneg hq0 _) (pow_nonneg hp _)
  have h1 : (q ^ k * p ^ m) ^ r ≤ q ^ ((1 - γ) * (r : ℝ)) := by
    calc (q ^ k * p ^ m) ^ r ≤ (q ^ (1 - γ)) ^ r := pow_le_pow_left₀ hx0 hkey r
      _ = q ^ ((1 - γ) * (r : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]
  have h2 : q ^ ((1 - γ) * (r : ℝ)) ≤ q ^ ((1 - γ) * (U0 : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hq
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hrU) (by linarith)
  calc (q ^ k * p ^ m) ^ r * q ^ (-(U0 : ℝ))
      ≤ q ^ ((1 - γ) * (U0 : ℝ)) * q ^ (-(U0 : ℝ)) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg hq0 _)
    _ = q ^ (-(γ * U0)) := by
        rw [← Real.rpow_add hqpos]
        congr 1
        ring

end KautzSingletonDD
