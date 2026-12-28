import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prime supply bound

Formalizes the elementary Chebyshev lower bound on the number of primes `π(2n)`
used to justify polynomial-time selection of fresh primes at every stage:

* `four_pow_le_mul_centralBinom`: `4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n`
  (largest binomial coefficient in row `2n`).
* `centralBinom_le_pow_primeCard`: `Nat.choose (2 * n) n ≤ (2 * n) ^ (primesLE (2 * n)).card`
  (each prime power `p^a` divides `binom(2n, n)` with exponent controlled by Legendre's floor
  formula, so the `p`-part of `binom(2n, n)` is at most `2n`).
* `prime_supply_bound`: `(4 ^ n : ℕ) ≤ (2 * n + 1) * (2 * n) ^ (primesLE (2 * n)).card`.
-/

namespace UnaryPinwheel

/-- Finset of primes `≤ m`. -/
def primesLE (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter Nat.Prime

/-- Largest binomial coefficient in row `2n`: `4^n ≤ (2n + 1) * binom(2n, n)`. -/
theorem four_pow_le_mul_centralBinom (n : ℕ) :
    4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := by
  have hsum : ∑ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k = 4 ^ n := by
    have h := Nat.sum_range_choose (2 * n)
    have h4 : 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
    rw [h, h4]
  have hmax : ∀ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k ≤ Nat.choose (2 * n) n := by
    intro k _
    have h := Nat.choose_le_middle k (2 * n)
    simpa [Nat.mul_div_cancel_left] using h
  calc 4 ^ n = ∑ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k := hsum.symm
    _ ≤ ∑ _k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) n := Finset.sum_le_sum hmax
    _ = (2 * n + 1) * Nat.choose (2 * n) n := by simp

/-- Each prime `p` appears in `Nat.choose (2n) n` with contribution `p^(v_p) ≤ 2n`. -/
lemma prime_pow_factorization_choose_le (n p : ℕ) (hn : 1 ≤ n) :
    p ^ (Nat.choose (2 * n) n).factorization p ≤ 2 * n :=
  Nat.pow_factorization_choose_le (by omega : 0 < 2 * n)

/-- Every prime factor of `binom(2n, n)` lies in `primesLE (2n)`. -/
lemma support_choose_subset_primesLE (n : ℕ) :
    (Nat.choose (2 * n) n).factorization.support ⊆ primesLE (2 * n) := by
  intro p hp
  have hmem := Nat.mem_primeFactors.mp (by
    rwa [← Nat.support_factorization])
  have hple : p ≤ 2 * n := by
    by_contra hgt
    have hpos : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
    have hdvd_fac : p ∣ (2 * n).factorial := by
      have : Nat.choose (2 * n) n ∣ (2 * n).factorial := by
        refine ⟨n.factorial * n.factorial, ?_⟩
        have := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
        have hsub : 2 * n - n = n := by omega
        rw [hsub] at this
        linarith
      exact hmem.2.1.trans this
    have hle_fac := (Nat.Prime.dvd_factorial hmem.1).mp hdvd_fac
    exact hgt hle_fac
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem.1⟩

/-- `(2n)^{π(2n)} ≥ binom(2n, n)` for all `n ≥ 1`. -/
theorem centralBinom_le_pow_primeCard (n : ℕ) (hn : 1 ≤ n) :
    Nat.choose (2 * n) n ≤ (2 * n) ^ (primesLE (2 * n)).card := by
  have hpos : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
  have hprod : Nat.choose (2 * n) n =
      ∏ p ∈ (Nat.choose (2 * n) n).factorization.support,
        p ^ (Nat.choose (2 * n) n).factorization p := by
    symm
    exact Nat.prod_factorization_pow_eq_self hpos.ne'
  rw [hprod]
  calc ∏ p ∈ (Nat.choose (2 * n) n).factorization.support,
          p ^ (Nat.choose (2 * n) n).factorization p
      ≤ ∏ _p ∈ (Nat.choose (2 * n) n).factorization.support, (2 * n) := by
          refine Finset.prod_le_prod fun p _ => prime_pow_factorization_choose_le n p hn
    _ = (2 * n) ^ (Nat.choose (2 * n) n).factorization.support.card := by simp
    _ ≤ (2 * n) ^ (primesLE (2 * n)).card :=
          Nat.pow_le_pow_right (by omega) (Finset.card_le_card (support_choose_subset_primesLE n))

/-- **Prime supply bound**:
    `4^n ≤ (2n + 1) * (2n)^{π(2n)}`. -/
theorem prime_supply_bound (n : ℕ) (hn : 1 ≤ n) :
    4 ^ n ≤ (2 * n + 1) * (2 * n) ^ (primesLE (2 * n)).card :=
  (four_pow_le_mul_centralBinom n).trans
    (Nat.mul_le_mul_left _ (centralBinom_le_pow_primeCard n hn))

end UnaryPinwheel

#print axioms UnaryPinwheel.four_pow_le_mul_centralBinom
#print axioms UnaryPinwheel.centralBinom_le_pow_primeCard
#print axioms UnaryPinwheel.prime_supply_bound
