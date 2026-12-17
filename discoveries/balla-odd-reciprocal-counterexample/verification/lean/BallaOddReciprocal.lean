import Mathlib.FieldTheory.Finite.GaloisField
import BallaOddReciprocal.BallaDefs
import BallaOddReciprocal.SymplecticGQ

/-!
# Infinite Counterexample Family to Conjecture 5.1 / Balla's Conjecture (Odd Reciprocal Case)

For every integer m >= 2, let q = 2^(2m+1) and k = 2^(m+1) >= 8.
The bipartite point-line incidence graph of the symplectic generalized quadrangle W(q) over
GaloisField 2 (2 * m + 1) yields n = 2 * (q + 1) * (q^2 + 1) equiangular lines in dimension
d = n - q * (q + 1)^2 / 2 with common angle cosine 1 / (2k + 1), strictly exceeding
Balla.ballaBound k d = max (Nat.choose (4 * k^2 + 4 * k) 2) (((k + 1) * (d - 1)) / k).
-/

theorem balla_odd_reciprocal_counterexample_infinite :
    ∀ m : ℕ, 2 ≤ m →
      let k : ℕ := 2 ^ (m + 1)
      3 ≤ k ∧
      ∃ d n : ℕ, 1 ≤ d ∧
        Balla.HasEquiangularLines d (1 / (2 * (k : ℝ) + 1)) n ∧
        Balla.ballaBound k d < n := by
  intro m hm
  let q : ℕ := 2 ^ (2 * m + 1)
  let k : ℕ := 2 ^ (m + 1)
  let v : ℕ := 2 * (q + 1) * (q ^ 2 + 1)
  let f : ℕ := q * (q + 1) ^ 2 / 2
  let d : ℕ := v - f
  have harith := Balla.balla_arithmetic_bounds m hm
  rcases harith with ⟨hk3, hd1, h2dvd, _, _, _, hbound⟩
  refine ⟨hk3, d, v, hd1, ?_, hbound⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : (2 * m + 1 : ℕ) ≠ 0 := by omega
  let _ : Fintype (GaloisField 2 (2 * m + 1)) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 (2 * m + 1)) := Classical.decEq _
  have hcard : Fintype.card (GaloisField 2 (2 * m + 1)) = q := by
    simpa [Nat.card_eq_fintype_card, q] using GaloisField.card 2 (2 * m + 1) hne
  have hk2 : k ^ 2 = 2 * Fintype.card (GaloisField 2 (2 * m + 1)) := by
    rw [hcard]
    dsimp only [k, q]
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  have h2dvdF :
      2 ∣ Fintype.card (GaloisField 2 (2 * m + 1)) *
        (Fintype.card (GaloisField 2 (2 * m + 1)) + 1) ^ 2 := by
    simpa [hcard] using h2dvd
  have hlines := Balla.SymplecticGQ.hasEquiangularLines_of_symplecticGQ
    (F := GaloisField 2 (2 * m + 1)) k hk2 h2dvdF
  simpa [hcard, d, v, f, k] using hlines
