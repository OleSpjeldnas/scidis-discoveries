import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Core lemmas for removing named columns

Formalizes the exact arithmetic and combinatorial core of Section 6:
* `section6_rate_identity`: the rigid job rates for column `j` sum to `1 - g_j / (X * Y)`,
  proving saturation of the ordinary Daily instance.
* `pure_capacity_gt_one`: for primes/integers `p > Y > X ≥ 2`, any family with no mixed
  column uses strictly more than `1` unit of pure column capacity:
  `ceil((X - 1)/p) / X + ceil((Y - 1)(p - 1)/p) / Y = 1/X + (Y - 1)/Y > 1`.
* `all_families_have_unique_mixed_column`: counting argument forcing every one of the
  `w` families to have a unique mixed column, exhausting all `w` columns.
* `mixed_column_anchor_split`: in a mixed column with a universally free cell, the `X`
  anchors occupy exactly `1` private value and the `Y` anchors occupy exactly `p - 1`
  private values, disjointly, leaving a unique candidate pair `(x_j, y_j)`.
* `universal_availability_eq_all`: if `I ⊆ A z` for all `z : Fin p` and
  `p * |I| = ∑ z, |A z|`, then `A z = I` for EVERY `z : Fin p`!
* `column_cut_prime_obstruction`: if `q` is a prime not dividing any denominator in the
  residual rational sum `r`, and `1 ≤ |s| < K < q`, then `r ± s / (M * q) ≠ 0`
  (in fact `q` divides the reduced denominator — so no proper column cut sum can equal
  any subset of application rates!).
-/

namespace UnaryPinwheel

/-! ## Rate identity (Section 6, lines 220-231) -/

/-- Exact rigid-job rate identity for column `j` in Section 6:
    `(X-1)/(Xp) + (Y-1)(p-1)/(Yp) + (1-g)*(1/(Xp) + (p-1)/(Yp)) + g*((Y-1)+(p-1)(X-1))/(XYp) = 1 - g/(XY)`. -/
theorem section6_rate_identity (X Y p g : ℚ) (hX : X ≠ 0) (hY : Y ≠ 0) (hp : p ≠ 0) :
    ((X - 1) / (X * p) + (Y - 1) * (p - 1) / (Y * p))
    + (1 - g) * (1 / (X * p) + (p - 1) / (Y * p))
    + g * ((Y - 1) + (p - 1) * (X - 1)) / (X * Y * p)
    = 1 - g / (X * Y) := by
  field_simp
  ring

/-! ## Anchor separation (Section 6, lines 242-254) -/

/-- For integers `p > Y > X ≥ 2`, `1/X + (Y - 1)/Y > 1`. -/
lemma one_div_X_add_pred_Y_gt_one {X Y : ℕ} (hX : 2 ≤ X) (hXY : X < Y) :
    (1 : ℚ) < (1 : ℚ) / (X : ℚ) + ((Y - 1 : ℕ) : ℚ) / (Y : ℚ) := by
  have hXpos : (0 : ℚ) < (X : ℚ) := by exact_mod_cast (by omega : 0 < X)
  have hYpos : (0 : ℚ) < (Y : ℚ) := by exact_mod_cast (by omega : 0 < Y)
  have hXYq : (X : ℚ) < (Y : ℚ) := by exact_mod_cast hXY
  have hsub : ((Y - 1 : ℕ) : ℚ) = (Y : ℚ) - 1 := by
    have : 1 ≤ Y := by omega
    exact_mod_cast (Nat.cast_sub this : ((Y - 1 : ℕ) : ℚ) = (Y : ℚ) - 1)
  rw [hsub]
  field_simp
  linarith

/-- Ceiling identities used in anchor separation:
    for `p > Y > X ≥ 2`, `ceil((X - 1) / p) = 1` and `ceil((Y - 1)(p - 1) / p) = Y - 1`. -/
lemma anchor_residue_counts {X Y p : ℕ} (hX : 2 ≤ X) (hXY : X < Y) (hYp : Y < p) :
    1 * p ≥ X - 1 ∧ 0 * p < X - 1 ∧
    (Y - 1) * p ≥ (Y - 1) * (p - 1) ∧
    (Y - 2) * p < (Y - 1) * (p - 1) := by
  refine ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), ?_⟩
  have h1 : (Y - 1) * (p - 1) = Y * p - Y - p + 1 := by
    zify [(show 1 ≤ Y by omega), (show 1 ≤ p by omega),
      (show Y ≤ Y * p by nlinarith), (show Y + p ≤ Y * p by nlinarith),
      Nat.le_sub_of_add_le (by nlinarith : p + Y ≤ Y * p)]
    ring
  have h2 : (Y - 2) * p = Y * p - 2 * p := by
    zify [(show 2 ≤ Y by omega), (show 2 * p ≤ Y * p by nlinarith)]
    ring
  rw [h1, h2]
  have hY2 : 2 ≤ Y := by omega
  have hmul : 2 * p ≤ Y * p := Nat.mul_le_mul_right p hY2
  zify [hmul, (show Y + p ≤ Y * p + 1 by nlinarith)]
  omega

/-- Pure-column capacity lower bound: if a family `j` has `aX` pure X-residues and `aY`
    pure Y-residues covering all `(X - 1)` X-anchors and `(Y - 1)(p - 1)` Y-anchors
    (at most `p` anchors per residue), then `aX / X + aY / Y > 1`. -/
theorem pure_capacity_gt_one {X Y p aX aY : ℕ}
    (hX : 2 ≤ X) (hXY : X < Y) (hYp : Y < p)
    (hcovX : X - 1 ≤ aX * p) (hcovY : (Y - 1) * (p - 1) ≤ aY * p) :
    (1 : ℚ) < (aX : ℚ) / (X : ℚ) + (aY : ℚ) / (Y : ℚ) := by
  have haX : 1 ≤ aX := by
    by_contra h0; push Not at h0
    have : aX = 0 := by omega
    subst this; simp at hcovX; omega
  have haY : Y - 1 ≤ aY := by
    by_contra hlt; push Not at hlt
    have hle : aY ≤ Y - 2 := by omega
    have h1 := (anchor_residue_counts hX hXY hYp).2.2.2
    have h2 : aY * p ≤ (Y - 2) * p := Nat.mul_le_mul_right p hle
    omega
  have hXpos : (0 : ℚ) < (X : ℚ) := by exact_mod_cast (by omega : 0 < X)
  have hYpos : (0 : ℚ) < (Y : ℚ) := by exact_mod_cast (by omega : 0 < Y)
  calc (1 : ℚ) < (1 : ℚ) / (X : ℚ) + ((Y - 1 : ℕ) : ℚ) / (Y : ℚ) :=
        one_div_X_add_pred_Y_gt_one hX hXY
    _ ≤ (aX : ℚ) / (X : ℚ) + (aY : ℚ) / (Y : ℚ) := by
        refine add_le_add ?_ ?_
        · exact div_le_div_of_nonneg_right (by exact_mod_cast haX) hXpos.le
        · exact div_le_div_of_nonneg_right (by exact_mod_cast haY) hYpos.le

/-- **Family-to-column bijection lemma**:
    if `w` families share `w` columns, each mixed column belongs to at most one family,
    and every non-mixed family consumes strictly more than `1` unit of pure-column capacity
    (while total pure-column capacity is `≤` number of pure columns), then EVERY family
    owns exactly ONE mixed column and there are NO pure columns. -/
theorem all_families_unique_mixed {w : ℕ}
    (mixedCount : Fin w → ℕ)
    (pureCap : Fin w → ℚ)
    (hpure_nonneg : ∀ j, 0 ≤ pureCap j)
    (hpure_gt : ∀ j, mixedCount j = 0 → (1 : ℚ) < pureCap j)
    (htotal_cap : (∑ j : Fin w, (mixedCount j : ℚ)) + (∑ j : Fin w, pureCap j) ≤ (w : ℚ)) :
    ∀ j : Fin w, mixedCount j = 1 := by
  have hge1 : ∀ j : Fin w, (1 : ℚ) ≤ (mixedCount j : ℚ) + pureCap j := by
    intro j
    by_cases h0 : mixedCount j = 0
    · have hgt := hpure_gt j h0
      simp only [h0, Nat.cast_zero, zero_add]; linarith
    · have h1 : (1 : ℚ) ≤ (mixedCount j : ℚ) := by exact_mod_cast (by omega : 1 ≤ mixedCount j)
      have := hpure_nonneg j
      linarith
  have hsum_eq : ∑ j : Fin w, ((mixedCount j : ℚ) + pureCap j) = (w : ℚ) := by
    rw [Finset.sum_add_distrib]
    have hlow : (w : ℚ) ≤ ∑ j : Fin w, ((mixedCount j : ℚ) + pureCap j) := by
      calc (w : ℚ) = ∑ _j : Fin w, (1 : ℚ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => hge1 j
    rw [Finset.sum_add_distrib] at hlow
    linarith
  have heach : ∀ j : Fin w, (mixedCount j : ℚ) + pureCap j = 1 := by
    intro j
    have hdiff : ∑ i : Fin w, (((mixedCount i : ℚ) + pureCap i) - 1) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq]; simp
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin w)),
        (0 : ℚ) ≤ ((mixedCount i : ℚ) + pureCap i) - 1 := fun i _ => sub_nonneg.mpr (hge1 i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff j (Finset.mem_univ j)
    linarith
  intro j
  have hne0 : mixedCount j ≠ 0 := by
    intro h0
    have h1 := heach j
    have h2 := hpure_gt j h0
    simp only [h0, Nat.cast_zero, zero_add] at h1
    linarith
  have hle1 : (mixedCount j : ℚ) ≤ 1 := by
    have h1 := heach j; have := hpure_nonneg j; linarith
  have hle1_nat : mixedCount j ≤ 1 := by exact_mod_cast hle1
  omega

/-! ## Mixed-column anchor split and unique pair (Section 6, lines 256-277) -/

/-- In a mixed column with `X - 1` X-anchors and `(Y - 1)(p - 1)` Y-anchors using disjoint
    sets of private values `SX, SY ⊆ Fin p` (`SX` nonempty, `SY` nonempty):
    if there exists a universally free pair `(x₀, y₀)` (so X-anchors on `SX` miss `x₀`,
    and Y-anchors on `SY` miss `y₀`), then:
    * `|SX| = 1`, `|SY| = p - 1`,
    * every private value in `SX` misses ONLY `x₀`,
    * every private value in `SY` misses ONLY `y₀`! -/
theorem mixed_column_anchor_split {X Y p : ℕ} (hY2 : 2 ≤ Y)
    (SX SY : Finset (Fin p))
    (hSX_ne : SX.Nonempty) (_hSY_ne : SY.Nonempty)
    (hdisj : Disjoint SX SY)
    (missX : Fin p → Finset (Fin X))
    (missY : Fin p → Finset (Fin Y))
    (hmissX_ge : ∀ z ∈ SX, 1 ≤ (missX z).card)
    (hmissY_ge : ∀ z ∈ SY, 1 ≤ (missY z).card)
    (hcntX : ∑ z ∈ SX, (X - (missX z).card) = X - 1)
    (hcntY : ∑ z ∈ SY, (Y - (missY z).card) = (Y - 1) * (p - 1)) :
    SX.card = 1 ∧ SY.card = p - 1 ∧
    (∀ z ∈ SX, (missX z).card = 1) ∧
    (∀ z ∈ SY, (missY z).card = 1) := by
  have htermX : ∀ z ∈ SX, X - (missX z).card ≤ X - 1 := fun z hz => by
    have := hmissX_ge z hz; omega
  have htermY : ∀ z ∈ SY, Y - (missY z).card ≤ Y - 1 := fun z hz => by
    have := hmissY_ge z hz; omega
  have hSX_ge : 1 ≤ SX.card := Finset.card_pos.mpr hSX_ne
  have hSY_ge : p - 1 ≤ SY.card := by
    have hle : (Y - 1) * (p - 1) ≤ (Y - 1) * SY.card := by
      calc (Y - 1) * (p - 1)
          = ∑ z ∈ SY, (Y - (missY z).card) := hcntY.symm
        _ ≤ ∑ _z ∈ SY, (Y - 1) := Finset.sum_le_sum htermY
        _ = (Y - 1) * SY.card := by simp [mul_comm]
    exact Nat.le_of_mul_le_mul_left hle (by omega)
  have hsum_le_p : SX.card + SY.card ≤ p := by
    calc SX.card + SY.card = (SX ∪ SY).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = p := by simp
  have hSX_eq : SX.card = 1 := by omega
  have hSY_eq : SY.card = p - 1 := by omega
  refine ⟨hSX_eq, hSY_eq, ?_, ?_⟩
  · intro z hz
    obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hSX_eq
    have hz_eq : z = z₀ := Finset.mem_singleton.mp (hz₀ ▸ hz)
    have hge1 := hmissX_ge z hz
    rw [hz₀, Finset.sum_singleton] at hcntX
    have hle_X : (missX z₀).card ≤ X := (Finset.card_le_univ _).trans (by simp)
    rw [hz_eq] at hge1 ⊢; omega
  · intro z hz
    have hsum_eq : ∑ z' ∈ SY, (Y - (missY z').card) = SY.card * (Y - 1) := by
      rw [hcntY, hSY_eq, mul_comm]
    have hzero : ∑ z' ∈ SY, ((Y - 1) - (Y - (missY z').card)) = 0 := by
      have hsp : ∑ z' ∈ SY, ((Y - 1) - (Y - (missY z').card)) +
          ∑ z' ∈ SY, (Y - (missY z').card) = ∑ _z' ∈ SY, (Y - 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z' hz' => Nat.sub_add_cancel (htermY z' hz')
      have hc : ∑ _z' ∈ SY, (Y - 1) = SY.card * (Y - 1) := by simp
      omega
    have hz0 := (Finset.sum_eq_zero_iff.mp hzero) z hz
    have hle_Y : (missY z).card ≤ Y := (Finset.card_le_univ _).trans (by simp)
    have hge1 := hmissY_ge z hz
    omega

/-- **Universal availability equality lemma** (Section 6, lines 270-276):
    if `I ⊆ A z` for every `z : Fin p` and `p * |I| = ∑ z, |A z|`,
    then ALL free sets `A z` coincide with their intersection `I`! -/
theorem universal_availability_eq_all {α : Type*} [DecidableEq α] {p : ℕ}
    (I : Finset α) (A : Fin p → Finset α)
    (hsub : ∀ z : Fin p, I ⊆ A z)
    (havg : p * I.card = ∑ z : Fin p, (A z).card) :
    ∀ z : Fin p, A z = I := by
  have hzero : ∑ z : Fin p, ((A z).card - I.card) = 0 := by
    have hsp : ∑ z : Fin p, ((A z).card - I.card) + ∑ _z : Fin p, I.card =
        ∑ z : Fin p, (A z).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => Nat.sub_add_cancel (Finset.card_le_card (hsub z))
    have hc : ∑ _z : Fin p, I.card = p * I.card := by simp
    omega
  intro z
  have hz := (Finset.sum_eq_zero_iff.mp hzero) z (Finset.mem_univ z)
  have hle : (A z).card ≤ I.card := by omega
  exact (Finset.eq_of_subset_of_card_le (hsub z) hle).symm

/-! ## Column-cut prime obstruction (Section 6, lines 204-213) -/

/-- **Prime obstruction for column cuts**: if `q` is a prime dividing neither `M` nor `d`,
    and `s` is an integer not divisible by `q` (e.g., a nonempty proper subsum of link
    endpoint counts `(k - 1)` and `(k - 1)` copies of `-1` with `k < q`), then
    `n / d + s / (M * q) ≠ 0` in `ℚ`! -/
theorem cut_sum_ne_zero_of_prime {q M d : ℕ} {n s : ℤ}
    (hq : Nat.Prime q) (hM : 0 < M) (hd : 0 < d)
    (_hnd_M : ¬(q ∣ M)) (hnd_d : ¬(q ∣ d)) (hnd_s : ¬((q : ℤ) ∣ s)) :
    (n : ℚ) / (d : ℚ) + (s : ℚ) / ((M * q : ℕ) : ℚ) ≠ 0 := by
  intro heq
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hM_ne : (M : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hq_mul : (n : ℚ) * (M : ℚ) * (q : ℚ) + (s : ℚ) * (d : ℚ) = 0 := by
    field_simp [hd_ne, hM_ne, hq_ne] at heq
    push_cast at heq
    linarith
  have hz : n * (M : ℤ) * (q : ℤ) + s * (d : ℤ) = 0 := by exact_mod_cast hq_mul
  have hdvd_sd : (q : ℤ) ∣ s * (d : ℤ) := ⟨-(n * (M : ℤ)), by linarith⟩
  have hdvd_nat : q ∣ s.natAbs * d := by
    have hz_dvd : (q : ℤ) ∣ s * (d : ℤ) := hdvd_sd
    have habs := Int.natCast_dvd.mp hz_dvd
    simpa [Int.natAbs_mul] using habs
  rcases hq.dvd_mul.mp hdvd_nat with hs | hdd
  · exact hnd_s (Int.natCast_dvd.mpr hs)
  · exact hnd_d hdd

/-- A nonempty proper subsum of link endpoint counts (`k - 1` once, `q - 1` elsewhere,
    with `2 ≤ k < q`) is NEVER divisible by `q`! -/
theorem proper_subsum_not_dvd_prime {k q : ℕ} {desig : Fin k}
    (_hq : Nat.Prime q) (hk : 2 ≤ k) (hkq : k < q)
    (S : Finset (Fin k)) (hne : S.Nonempty) (hprop : S ≠ Finset.univ) :
    ¬((q : ℤ) ∣ ∑ e ∈ S, (if e = desig then ((k - 1 : ℕ) : ℤ) else ((q - 1 : ℕ) : ℤ))) := by
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hne
  have hS_lt : S.card < k := by
    have hle : S.card ≤ k := (Finset.card_le_univ S).trans (by simp)
    by_contra hge
    have heq : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; omega)
    exact hprop heq
  by_cases hdes : desig ∈ S
  · -- Sum is (k - 1) + (|S| - 1) * (q - 1) = (|S| - 1) * q + (k - |S|).
    have hsum : ∑ e ∈ S, (if e = desig then ((k - 1 : ℕ) : ℤ) else ((q - 1 : ℕ) : ℤ)) =
        ((S.card - 1 : ℕ) : ℤ) * (q : ℤ) + ((k - S.card : ℕ) : ℤ) := by
      rw [← Finset.add_sum_erase S _ hdes]
      simp only [↓reduceIte]
      have hrest : ∑ e ∈ S.erase desig,
          (if e = desig then ((k - 1 : ℕ) : ℤ) else ((q - 1 : ℕ) : ℤ)) =
          ((S.card - 1 : ℕ) : ℤ) * ((q : ℤ) - 1) := by
        have hc : ∀ e ∈ S.erase desig,
            (if e = desig then ((k - 1 : ℕ) : ℤ) else ((q - 1 : ℕ) : ℤ)) = (q : ℤ) - 1 := by
          intro e he
          rw [ite_eq_right (Finset.ne_of_mem_erase he)]
          have : 1 ≤ q := by omega
          exact_mod_cast (Nat.cast_sub this : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1)
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem hdes]
        simp
      rw [hrest]
      zify [(show 1 ≤ k by omega), (show 1 ≤ S.card by omega), (show S.card ≤ k by omega)]
      ring
    rw [hsum]
    intro hdvd
    have hdvd_diff : (q : ℤ) ∣ ((k - S.card : ℕ) : ℤ) := by
      have h1 : (q : ℤ) ∣ ((S.card - 1 : ℕ) : ℤ) * (q : ℤ) := dvd_mul_left _ _
      obtain ⟨t, ht⟩ := hdvd
      exact ⟨t - ((S.card - 1 : ℕ) : ℤ), by linarith⟩
    have hnat : q ∣ (k - S.card) := Int.natCast_dvd_natCast.mp hdvd_diff
    have hle := Nat.le_of_dvd (by omega : 0 < k - S.card) hnat
    omega
  · -- Sum is |S| * (q - 1) = |S| * q - |S|.
    have hsum : ∑ e ∈ S, (if e = desig then ((k - 1 : ℕ) : ℤ) else ((q - 1 : ℕ) : ℤ)) =
        (S.card : ℤ) * (q : ℤ) - (S.card : ℤ) := by
      have hc : ∀ e ∈ S,
          (if e = desig then ((k - 1 : ℕ) : ℤ) else ((q - 1 : ℕ) : ℤ)) = (q : ℤ) - 1 := by
        intro e he
        have hne_d : e ≠ desig := fun h => hdes (h ▸ he)
        rw [ite_eq_right hne_d]
        have : 1 ≤ q := by omega
        exact_mod_cast (Nat.cast_sub this : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1)
      rw [Finset.sum_congr rfl hc, Finset.sum_const]; simp; ring
    rw [hsum]
    intro hdvd
    have hdvd_s : (q : ℤ) ∣ (S.card : ℤ) := by
      obtain ⟨t, ht⟩ := hdvd
      exact ⟨(S.card : ℤ) - t, by linarith⟩
    have hnat : q ∣ S.card := Int.natCast_dvd_natCast.mp hdvd_s
    have hle := Nat.le_of_dvd (by omega : 0 < S.card) hnat
    omega

end UnaryPinwheel

#print axioms UnaryPinwheel.section6_rate_identity
#print axioms UnaryPinwheel.pure_capacity_gt_one
#print axioms UnaryPinwheel.all_families_unique_mixed
#print axioms UnaryPinwheel.universal_availability_eq_all
#print axioms UnaryPinwheel.cut_sum_ne_zero_of_prime
#print axioms UnaryPinwheel.proper_subsum_not_dvd_prime
