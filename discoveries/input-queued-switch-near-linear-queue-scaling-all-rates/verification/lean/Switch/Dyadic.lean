import Switch.Statements
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Balanced halving of a bipartite multigraph and online dyadic distribution of batches -/

open scoped BigOperators

namespace Switch
namespace DyadicAux

/-! ## Splitting every port into groups of two edges -/

/-- Refinement of `M`: the edges at each port are grouped in pairs. -/
lemma refine_exists {n N : ℕ} : ∀ (T : ℕ) (M : QMat n), total M = T → (∀ v, deg M v ≤ 2 * N) →
    ∃ R : Fin n × Fin N → Fin n × Fin N → ℕ,
      (∀ i j, M i j = ∑ p, ∑ q, R (i, p) (j, q)) ∧
      (∀ x, ∑ y, R x y = min 2 (deg M (.inl x.1) - 2 * x.2)) ∧
      (∀ y, ∑ x, R x y = min 2 (deg M (.inr y.1) - 2 * y.2)) := by
  intro T
  induction T with
  | zero =>
    intro M hM _
    have h0 : ∀ i j, M i j = 0 := by
      intro i j
      simp only [total, Finset.sum_eq_zero_iff, Finset.mem_univ, true_imp_iff] at hM
      exact hM i j
    refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩ <;> simp [h0, deg]
  | succ T ih =>
    intro M hM hdeg
    obtain ⟨i0, j0, hpos⟩ : ∃ i j, 0 < M i j := by
      by_contra hcon
      push Not at hcon
      have : total M = 0 := by
        simp only [total, Finset.sum_eq_zero_iff, Finset.mem_univ, true_imp_iff]
        intro i j
        exact Nat.le_zero.mp (hcon i j)
      omega
    let M0 : QMat n := fun i j => M i j - if i = i0 ∧ j = j0 then 1 else 0
    have hM0 : ∀ i j, M i j = M0 i j + if i = i0 ∧ j = j0 then 1 else 0 := by
      intro i j
      by_cases h : i = i0 ∧ j = j0
      · obtain ⟨rfl, rfl⟩ := h
        simp only [M0, and_self, ite_true]; omega
      · simp [M0, h]
    have hl : ∀ i, deg M (.inl i) = deg M0 (.inl i) + if i = i0 then 1 else 0 := by
      intro i
      simp only [deg, hM0, Finset.sum_add_distrib]
      by_cases h : i = i0 <;> simp [h]
    have hr : ∀ j, deg M (.inr j) = deg M0 (.inr j) + if j = j0 then 1 else 0 := by
      intro j
      simp only [deg, hM0, Finset.sum_add_distrib]
      by_cases h : j = j0 <;> simp [h]
    have ht : total M0 = T := by
      have h1 : total M = ∑ i, deg M (.inl i) := rfl
      have h2 : total M0 = ∑ i, deg M0 (.inl i) := rfl
      simp only [hl, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
      omega
    obtain ⟨R, hR, hRl, hRr⟩ := ih M0 ht (by
      rintro (i | j)
      · have := hdeg (.inl i); rw [hl] at this; omega
      · have := hdeg (.inr j); rw [hr] at this; omega)
    have hi0 := hdeg (.inl i0)
    have hj0 := hdeg (.inr j0)
    rw [hl, ite_eq_left rfl] at hi0
    rw [hr, ite_eq_left rfl] at hj0
    let p0 : Fin N := ⟨deg M0 (.inl i0) / 2, by omega⟩
    let q0 : Fin N := ⟨deg M0 (.inr j0) / 2, by omega⟩
    refine ⟨fun x y => R x y + if x = (i0, p0) ∧ y = (j0, q0) then 1 else 0, ?_, ?_, ?_⟩
    · intro i j
      rw [hM0, hR]
      simp only [Finset.sum_add_distrib, Prod.mk.injEq]
      congr 1
      by_cases h : i = i0 <;> by_cases h' : j = j0 <;> simp [h, h', ite_and]
    · rintro ⟨i, p⟩
      simp only [Finset.sum_add_distrib, hRl, hl, ite_and, Finset.sum_ite_irrel,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Prod.mk.injEq]
      by_cases h : i = i0
      · subst h
        by_cases h' : p = p0
        · subst h'; simp only [p0, ite_true]; omega
        · have : (p : ℕ) ≠ deg M0 (.inl i) / 2 := fun e => h' (Fin.ext e)
          simp only [h', ite_true, ite_false]; omega
      · simp [h]
    · rintro ⟨j, q⟩
      simp only [Finset.sum_add_distrib, hRr, hr, ite_and,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq]
      by_cases h : j = j0
      · subst h
        by_cases h' : q = q0
        · subst h'; simp only [q0, ite_true]; omega
        · have : (q : ℕ) ≠ deg M0 (.inr j) / 2 := fun e => h' (Fin.ext e)
          simp only [h', ite_true, ite_false]; omega
      · simp [h]

lemma sum_min_one (δ N : ℕ) : 2 * ∑ p : Fin N, min 1 (δ - 2 * (p : ℕ)) ≤ δ + 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun p => min 1 (δ - 2 * p)) N]
  have : ∑ p ∈ Finset.range N, min 1 (δ - 2 * p) ≤ min N ((δ + 1) / 2) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ]; omega
  omega

/-- A 0-1 row with at most one `true` has sum at most one. -/
lemma sum_toNat_le_one {α : Type*} [Fintype α] (f : α → Bool)
    (h : ∀ x y, f x = true → f y = true → x = y) : ∑ x, (f x).toNat ≤ 1 := by
  by_cases hx : ∃ x, f x = true
  · obtain ⟨x, hx⟩ := hx
    rw [Finset.sum_eq_single x]
    · exact Bool.toNat_le _
    · intro y _ hy
      have : f y ≠ true := fun e => hy (h y x e hx)
      simp [this]
    · simp
  · push Not at hx
    simp [hx]

/-- Merging the groups of a matching dominated by the refinement gives degrees `≤ ⌈deg/2⌉`. -/
lemma merge_deg {n N : ℕ} {M : QMat n} (R : Fin n × Fin N → Fin n × Fin N → ℕ)
    (hRl : ∀ x, ∑ y, R x y = min 2 (deg M (.inl x.1) - 2 * x.2))
    (hRr : ∀ y, ∑ x, R x y = min 2 (deg M (.inr y.1) - 2 * y.2))
    (s : Fin n × Fin N → Fin n × Fin N → Bool)
    (h1 : ∀ x y y', s x y = true → s x y' = true → y = y')
    (h2 : ∀ x x' y, s x y = true → s x' y = true → x = x')
    (hs : ∀ x y, (s x y).toNat ≤ R x y) (v : Port n) :
    2 * deg (fun i j => ∑ p, ∑ q, (s (i, p) (j, q)).toNat) v ≤ deg M v + 1 := by
  rcases v with i | j
  · refine le_trans (Nat.mul_le_mul_left 2 ?_) (sum_min_one (deg M (.inl i)) N)
    simp only [deg]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← Fintype.sum_prod_type (fun y : Fin n × Fin N => (s (i, p) y).toNat)]
    have a1 := sum_toNat_le_one (s (i, p)) (h1 (i, p))
    have a2 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hs (i, p) y
    rw [hRl] at a2
    simp only [deg] at a2
    omega
  · refine le_trans (Nat.mul_le_mul_left 2 ?_) (sum_min_one (deg M (.inr j)) N)
    simp only [deg]
    have e : ∑ i, ∑ p, ∑ q, (s (i, p) (j, q)).toNat = ∑ q, ∑ x, (s x (j, q)).toNat := by
      rw [← Fintype.sum_prod_type (fun x : Fin n × Fin N => ∑ q, (s x (j, q)).toNat)]
      exact Finset.sum_comm
    rw [e]
    refine Finset.sum_le_sum fun q _ => ?_
    have a1 := sum_toNat_le_one (fun x => s x (j, q)) (fun x x' => h2 x x' (j, q))
    have a2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hs x (j, q)
    rw [hRr] at a2
    simp only [deg] at a2
    omega

/-- Balanced halving. -/
lemma halving (hK : KoenigStatement) {n : ℕ} (M : QMat n) :
    ∃ H H' : QMat n, (∀ i j, H i j + H' i j = M i j) ∧
      (∀ v, 2 * deg H v ≤ deg M v + 1) ∧ ∀ v, 2 * deg H' v ≤ deg M v + 1 := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ v, deg M v ≤ 2 * N :=
    ⟨∑ v, deg M v, fun v => by
      have := Finset.single_le_sum (f := deg M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      omega⟩
  obtain ⟨R, hR, hRl, hRr⟩ := refine_exists (N := N) _ M rfl hN
  let e : Fin n × Fin N ≃ Fin (n * N) := finProdFinEquiv
  obtain ⟨s, hs⟩ := hK (n * N) 2 (fun x y => R (e.symm x) (e.symm y)) (by
    rintro (x | y)
    · simp only [deg]
      rw [Equiv.sum_comp e.symm (fun y => R (e.symm x) y), hRl]; exact min_le_left _ _
    · simp only [deg]
      rw [Equiv.sum_comp e.symm (fun x => R x (e.symm y)), hRr]; exact min_le_left _ _)
  have hs' : ∀ x y, R x y = ((s 0).1 (e x) (e y)).toNat + ((s 1).1 (e x) (e y)).toNat := by
    intro x y
    have := hs (e x) (e y)
    simpa [Fin.sum_univ_two] using this
  have key : ∀ c : Fin 2, (∀ x y, ((s c).1 (e x) (e y)).toNat ≤ R x y) → ∀ v,
      2 * deg (fun i j => ∑ p, ∑ q, ((s c).1 (e (i, p)) (e (j, q))).toNat) v ≤ deg M v + 1 := by
    intro c hc v
    exact merge_deg R hRl hRr (fun x y => (s c).1 (e x) (e y))
      (fun x y y' h h' => e.injective ((s c).2.1 _ _ _ h h'))
      (fun x x' y h h' => e.injective ((s c).2.2 _ _ _ h h')) hc v
  refine ⟨_, _, ?_, key 0 (fun x y => by rw [hs']; omega), key 1 (fun x y => by rw [hs']; omega)⟩
  intro i j
  rw [hR]
  simp only [hs', Finset.sum_add_distrib]

/-! ## The recursion over the scales -/

lemma deg_add {n : ℕ} (A B : QMat n) (v : Port n) : deg (A + B) v = deg A v + deg B v := by
  rcases v with i | j <;> simp [deg, Finset.sum_add_distrib]

lemma deg_sum {n : ℕ} {ι : Type*} (S : Finset ι) (A : ι → QMat n) (v : Port n) :
    deg (∑ a ∈ S, A a) v = ∑ a ∈ S, deg (A a) v := by
  rcases v with i | j
  · simp only [deg, Finset.sum_apply]; exact Finset.sum_comm
  · simp only [deg, Finset.sum_apply]; exact Finset.sum_comm

/-- What a block `b` of scale `k` has to send, with `r` scales (`k, …, k+r-1`) in use.
`h0`, `h1` are the two halves, `Z k b` the new batches of scale `k`. -/
def inh {n : ℕ} (h0 h1 : QMat n → QMat n) (Z : ℕ → ℕ → QMat n) : ℕ → ℕ → ℕ → QMat n
  | 0, _, _ => 0
  | r + 1, k, b =>
    (if b % 2 = 0 then h0 (inh h0 h1 Z r (k + 1) (b / 2)) else h1 (inh h0 h1 Z r (k + 1) (b / 2)))
      + Z k b

variable {n : ℕ} {h0 h1 : QMat n → QMat n}

lemma inh_causal (Z Z' : ℕ → ℕ → QMat n) : ∀ r k b,
    (∀ k' b', b' * 2 ^ k' ≤ b * 2 ^ k → Z k' b' = Z' k' b') →
    inh h0 h1 Z r k b = inh h0 h1 Z' r k b := by
  intro r
  induction r with
  | zero => intros; rfl
  | succ r ih =>
    intro k b h
    have hb : b / 2 * 2 ^ (k + 1) ≤ b * 2 ^ k := by
      calc b / 2 * 2 ^ (k + 1) = (b / 2 * 2) * 2 ^ k := by ring
        _ ≤ b * 2 ^ k := Nat.mul_le_mul_right _ (Nat.div_mul_le_self b 2)
    simp only [inh]
    rw [ih (k + 1) (b / 2) (fun k' b' hh => h k' b' (hh.trans hb)), h k b le_rfl]

lemma inh_deg (h0d : ∀ M v, 2 * deg (h0 M) v ≤ deg M v + 1)
    (h1d : ∀ M v, 2 * deg (h1 M) v ≤ deg M v + 1)
    (Z : ℕ → ℕ → QMat n) (v : Port n) (Γ : ℕ → ℝ) (hZ : ∀ k b, (deg (Z k b) v : ℝ) ≤ Γ k) :
    ∀ r k b, (deg (inh h0 h1 Z r k b) v : ℝ) ≤ 1 + ∑ s ∈ Finset.range r, Γ (k + s) / 2 ^ s := by
  intro r
  induction r with
  | zero => intro k b; rcases v with i | j <;> simp [inh, deg]
  | succ r ih =>
    intro k b
    have hi := ih (k + 1) (b / 2)
    have hz := hZ k b
    have hh : ∀ X : QMat n, (2:ℝ) * deg (if b % 2 = 0 then h0 X else h1 X) v ≤ deg X v + 1 := by
      intro X
      split_ifs
      · exact_mod_cast h0d X v
      · exact_mod_cast h1d X v
    have hx := hh (inh h0 h1 Z r (k + 1) (b / 2))
    have e : ∑ s ∈ Finset.range r, Γ (k + (s + 1)) / 2 ^ (s + 1) =
        (∑ s ∈ Finset.range r, Γ (k + 1 + s) / 2 ^ s) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show k + (s + 1) = k + 1 + s by ring, pow_succ, div_div]
    simp only [inh]
    rw [deg_add, Nat.cast_add, Finset.sum_range_succ', e]
    simp only [add_zero, pow_zero, div_one]
    linarith

lemma inh_prefix (hs : ∀ M i j, h0 M i j + h1 M i j = M i j) (Z : ℕ → ℕ → QMat n) (i j : Fin n)
    (r k B : ℕ) :
    ∑ b ∈ Finset.range (B / 2), inh h0 h1 Z r (k + 1) b i j + ∑ b ∈ Finset.range B, Z k b i j
      ≤ ∑ b ∈ Finset.range B, inh h0 h1 Z (r + 1) k b i j ∧
    ∑ b ∈ Finset.range B, inh h0 h1 Z (r + 1) k b i j ≤
    ∑ b ∈ Finset.range ((B + 1) / 2), inh h0 h1 Z r (k + 1) b i j +
      ∑ b ∈ Finset.range B, Z k b i j := by
  have even : ∀ c, ∑ b ∈ Finset.range (2 * c), inh h0 h1 Z (r + 1) k b i j =
      ∑ b ∈ Finset.range c, inh h0 h1 Z r (k + 1) b i j + ∑ b ∈ Finset.range (2 * c), Z k b i j := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      have e1 : (2 * c) % 2 = 0 := by omega
      have e2 : (2 * c + 1) % 2 ≠ 0 := by omega
      have e3 : 2 * c / 2 = c := by omega
      have e4 : (2 * c + 1) / 2 = c := by omega
      have := hs (inh h0 h1 Z r (k + 1) c) i j
      rw [show 2 * (c + 1) = 2 * c + 1 + 1 by ring]
      simp only [Finset.sum_range_succ, ih]
      simp only [inh, e1, e2, e3, e4, ite_true, ite_false, Pi.add_apply]
      omega
  rcases Nat.even_or_odd' B with ⟨c, rfl | rfl⟩
  · rw [even, show 2 * c / 2 = c by omega, show (2 * c + 1) / 2 = c by omega]
    exact ⟨le_rfl, le_rfl⟩
  · have e1 : (2 * c) % 2 = 0 := by omega
    have e3 : 2 * c / 2 = c := by omega
    have := hs (inh h0 h1 Z r (k + 1) c) i j
    rw [show (2 * c + 1) / 2 = c by omega, show (2 * c + 1 + 1) / 2 = c + 1 by omega,
      Finset.sum_range_succ _ (2 * c), Finset.sum_range_succ _ (2 * c), Finset.sum_range_succ _ c,
      even]
    simp only [inh, e1, e3, ite_true, Pi.add_apply]
    omega

lemma ceil_half (B s : ℕ) :
    ((B + 1) / 2 + 2 ^ s - 1) / 2 ^ s = (B + 2 ^ (s + 1) - 1) / 2 ^ (s + 1) := by
  have h := Nat.one_le_two_pow (n := s)
  have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
  rw [h2, ← Nat.div_div_eq_div_mul]
  congr 1
  omega

lemma inh_cumul (hs : ∀ M i j, h0 M i j + h1 M i j = M i j) (Z : ℕ → ℕ → QMat n) (i j : Fin n) :
    ∀ r k B,
    ∑ s ∈ Finset.range r, ∑ b ∈ Finset.range (B / 2 ^ s), Z (k + s) b i j
      ≤ ∑ b ∈ Finset.range B, inh h0 h1 Z r k b i j ∧
    ∑ b ∈ Finset.range B, inh h0 h1 Z r k b i j ≤
      ∑ s ∈ Finset.range r, ∑ b ∈ Finset.range ((B + 2 ^ s - 1) / 2 ^ s), Z (k + s) b i j := by
  intro r
  induction r with
  | zero => intro k B; simp [inh]
  | succ r ih =>
    intro k B
    obtain ⟨p1, p2⟩ := inh_prefix hs Z i j r k B
    have l := (ih (k + 1) (B / 2)).1
    have u := (ih (k + 1) ((B + 1) / 2)).2
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [ceil_half, Nat.div_div_eq_div_mul, ← pow_succ', add_assoc, add_comm 1] at l u
    simp only [pow_zero, Nat.div_one, add_zero, Nat.add_sub_cancel]
    exact ⟨(Nat.add_le_add_right l _).trans p1, p2.trans (Nat.add_le_add_right u _)⟩

/-- Regrouping a sum over the streams by scale. -/
lemma sum_by_scale {J R : Type*} [Fintype J] [AddCommMonoid R] (k : J → ℕ) (K : ℕ)
    (hK : ∀ a, k a < K) (f : J → ℕ → R) :
    ∑ s ∈ Finset.range K, ∑ a ∈ Finset.univ.filter (fun a => k a = s), f a s = ∑ a, f a (k a) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range K) (g := k)
    (fun a _ => Finset.mem_range.mpr (hK a))]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.mp ha).2]

end DyadicAux

open DyadicAux in
theorem dyadic (hK : KoenigStatement) : DyadicStatement := by
  intro n J _ k g d hd
  choose h0 h1 hs h0d h1d using fun M : QMat n => halving hK M
  obtain ⟨K, hKk⟩ : ∃ K, ∀ a, k a < K :=
    ⟨∑ a, k a + 1, fun a => Nat.lt_succ_of_le
      (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))⟩
  let Z : (J → ℕ → QMat n) → ℕ → ℕ → QMat n :=
    fun Y s b => ∑ a ∈ Finset.univ.filter (fun a => k a = s), Y a b
  refine ⟨fun Y b => inh h0 h1 (Z Y) K 0 b, ?_, ?_⟩
  · intro Y Y' b h
    refine inh_causal _ _ _ _ _ fun k' b' hb => Finset.sum_congr rfl fun a ha => h a b' ?_
    rw [(Finset.mem_filter.mp ha).2]
    simpa using hb
  · intro Y hY
    constructor
    · intro b v
      have := inh_deg h0d h1d (Z Y) v
        (fun s => ∑ a ∈ Finset.univ.filter (fun a => k a = s), g a v) (by
          intro s b
          simp only [Z, deg_sum, Nat.cast_sum]
          exact Finset.sum_le_sum fun a _ => hY a b v) K 0 b
      simp only [zero_add, Finset.sum_div] at this
      rw [sum_by_scale k K hKk (fun a s => g a v / 2 ^ s)] at this
      exact_mod_cast this.trans (hd v)
    · intro i j B
      have := inh_cumul hs (Z Y) i j K 0 B
      have e : ∀ c : ℕ → ℕ, ∑ s ∈ Finset.range K, ∑ b ∈ Finset.range (c s), Z Y (0 + s) b i j =
          ∑ a, ∑ b ∈ Finset.range (c (k a)), Y a b i j := by
        intro c
        rw [← sum_by_scale k K hKk (fun a s => ∑ b ∈ Finset.range (c s), Y a b i j)]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Z, zero_add, Finset.sum_apply]
        exact Finset.sum_comm
      rw [e (fun s => B / 2 ^ s), e (fun s => (B + 2 ^ s - 1) / 2 ^ s)] at this
      exact this

end Switch
