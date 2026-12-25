import QFnnReachDefs

/-!
# Bit-level lemmas: word layout, pinning, mantissa construction, the exact shift lemma.
-/

namespace QFnnReach

theorem ifP {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ifN {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

/-- Mantissa position `j ∈ [1, p]` of a float (bit of weight `2^-j`); `false` outside. -/
def mb (p : Nat) (x : Flt) (j : Nat) : Bool := decide (1 ≤ j ∧ j ≤ p) && x.k.testBit (p - j)

theorem testBit_ge {x n i : Nat} (hx : x < 2 ^ n) (hi : n ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

theorem eq_of_bits_lt {x y n : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : ∀ i, i < n → x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact h i hi
  · rw [testBit_ge hx (by omega), testBit_ge hy (by omega)]

theorem testBit_two_mul (a i : Nat) :
    (2 * a).testBit i = (decide (1 ≤ i) && a.testBit (i - 1)) := by
  have : 2 * a = a * 2 ^ 1 := by rw [Nat.pow_one, Nat.mul_comm]
  rw [this, Nat.testBit_mul_two_pow]

theorem testBit_LOW (E i : Nat) : (LOW E).testBit i = decide (i < E + 1) := by
  unfold LOW; exact Nat.testBit_two_pow_sub_one _ _

theorem bit_mant {p E j : Nat} (h1 : 1 ≤ j) (h2 : j ≤ p) (x : Flt) :
    bit p E x (E + j) = mb p x j := by
  unfold bit mb
  rw [ifN (by omega), ifN (by omega), ifP (by omega)]
  rw [show E + p - (E + j) = p - j by omega]
  simp [h1, h2]

/-- Pinning a whole word to the constant `2a` forces the float `2^a` (sign 0, mantissa 0). -/
theorem pin_iff {p E a : Nat} {x : Flt} (hx : x.wf p E) (ha : a < 2 ^ E) :
    (∀ i, i < 1 + E + p → bit p E x i = (2 * a).testBit i) ↔ x = ⟨false, a, 0⟩ := by
  constructor
  · intro h
    have hs : x.s = false := by
      have := h 0 (by omega)
      simpa [bit, testBit_two_mul] using this
    have he : x.e = a := by
      apply eq_of_bits_lt hx.1 ha
      intro i hi
      have := h (i + 1) (by omega)
      unfold bit at this
      rw [ifN (by omega), ifP (by omega), testBit_two_mul] at this
      simpa using this
    have hk : x.k = 0 := by
      apply eq_of_bits_lt hx.2 (Nat.two_pow_pos p)
      intro i hi
      have := h (E + p - i) (by omega)
      unfold bit at this
      rw [ifN (by omega), ifN (by omega), ifP (by omega), testBit_two_mul,
        show E + p - (E + p - i) = i by omega, testBit_ge ha (by omega : E ≤ E + p - i - 1)] at this
      simpa using this
    cases x
    simp only at hs he hk
    subst hs he hk
    rfl
  · intro h i _
    subst h
    rw [testBit_two_mul]
    unfold bit
    by_cases h0 : i = 0
    · simp [h0]
    · rw [ifN h0]
      by_cases hE : i ≤ E
      · rw [ifP hE]; simp; omega
      · rw [ifN hE, testBit_ge ha (by omega : E ≤ i - 1)]
        split <;> simp

/-- Masking out the mantissa and comparing with `0` forces sign 0 and exponent 0. -/
theorem free_iff {p E : Nat} {x : Flt} (hx : x.wf p E) :
    (∀ i, i < 1 + E + p → (bit p E x i && (LOW E).testBit i) = (0 : Nat).testBit i) ↔
      (x.s = false ∧ x.e = 0) := by
  constructor
  · intro h
    have hs : x.s = false := by
      have := h 0 (by omega)
      unfold bit at this
      rw [ifP rfl, testBit_LOW] at this
      simpa using this
    refine ⟨hs, ?_⟩
    apply eq_of_bits_lt hx.1 (Nat.two_pow_pos E)
    intro i hi
    have := h (i + 1) (by omega)
    unfold bit at this
    rw [ifN (by omega), ifP (by omega), testBit_LOW] at this
    simp at this
    rw [Nat.zero_testBit]
    cases hb : x.e.testBit i
    · rfl
    · exact absurd (this hb) (by omega)
  · intro ⟨hs, he⟩ i _
    rw [testBit_LOW, Nat.zero_testBit]
    unfold bit
    by_cases h0 : i = 0
    · simp [h0, hs]
    · rw [ifN h0]
      by_cases hE : i ≤ E
      · rw [ifP hE, he, Nat.zero_testBit]; simp
      · rw [ifN hE]
        have : decide (i < E + 1) = false := by simp; omega
        rw [this]; simp

/-! ## Building mantissas from position predicates -/

def natOfBits (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => natOfBits g n + (if g n then 2 ^ n else 0)

theorem natOfBits_lt (g : Nat → Bool) : ∀ n, natOfBits g n < 2 ^ n
  | 0 => by simp [natOfBits]
  | n + 1 => by
    have := natOfBits_lt g n
    simp only [natOfBits, Nat.pow_succ]
    split <;> omega

theorem natOfBits_testBit (g : Nat → Bool) : ∀ n i, (natOfBits g n).testBit i = (decide (i < n) && g i)
  | 0, i => by simp [natOfBits]
  | n + 1, i => by
    have hlt := natOfBits_lt g n
    have ih := natOfBits_testBit g n i
    simp only [natOfBits]
    cases hg : g n
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      by_cases h : i < n
      · simp [h, show i < n + 1 by omega]
      · by_cases h' : i = n
        · subst h'; simp [hg]
        · simp [h, show ¬ i < n + 1 by omega]
    · simp only [↓reduceIte]
      rw [Nat.add_comm]
      by_cases h : i < n
      · rw [Nat.testBit_two_pow_add_gt h, ih]; simp [h, show i < n + 1 by omega]
      · by_cases h' : i = n
        · subst h'; rw [Nat.testBit_two_pow_add_eq, testBit_ge hlt (Nat.le_refl _)]; simp [hg]
        · have : 2 ^ n + natOfBits g n < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
          rw [testBit_ge this (by omega)]
          simp [show ¬ i < n + 1 by omega]

theorem natOfBits_false (g : Nat → Bool) (hg : ∀ i, g i = false) (n : Nat) : natOfBits g n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [natOfBits_testBit, hg]

/-- The mantissa whose position `j` carries `f j`. -/
def kOf (p : Nat) (f : Nat → Bool) : Nat := natOfBits (fun i => f (p - i)) p

theorem kOf_lt (p : Nat) (f : Nat → Bool) : kOf p f < 2 ^ p := natOfBits_lt _ _

theorem mb_kOf (p : Nat) (f : Nat → Bool) (s : Bool) (e j : Nat) :
    mb p ⟨s, e, kOf p f⟩ j = (decide (1 ≤ j ∧ j ≤ p) && f j) := by
  unfold mb kOf
  by_cases h : 1 ≤ j ∧ j ≤ p
  · simp only [natOfBits_testBit, show p - j < p by omega, show p - (p - j) = j by omega]
    simp
  · simp [h]

/-! ## The exact shift lemma -/

theorem shift_lt {p d k : Nat} (hd1 : 1 ≤ d) (hdp : d ≤ p) (hk : k < 2 ^ p) :
    2 ^ (p - d) + k / 2 ^ d < 2 ^ p := by
  have h1 : k / 2 ^ d < 2 ^ (p - d) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d), ← Nat.pow_add, Nat.sub_add_cancel hdp]
    exact hk
  have h2 : 2 ^ (p - d + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at h2
  omega

/-- Adding `2^d` (exponent `d`, mantissa `0`) to an exponent-0 float whose mantissa vanishes
on the last `d` positions is exact, and yields the mantissa shifted by `d`. -/
theorem shift_exact {p E : Nat} (A : Arith p E) (y : Flt) (d : Nat) (hs : y.s = false)
    (he : y.e = 0) (hk : y.k < 2 ^ p) (hdiv : ∀ i, i < d → y.k.testBit i = false)
    (hd1 : 1 ≤ d) (hdp : d ≤ p) (hdE : d < 2 ^ E) :
    A.addR ⟨false, d, 0⟩ y = ⟨false, d, 2 ^ (p - d) + y.k / 2 ^ d⟩ := by
  apply A.add_exact _ _ _ rfl hs rfl ⟨hdE, shift_lt hd1 hdp hk⟩
  have hmod : y.k % 2 ^ d = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < d
    · simp [hdiv i hi]
    · simp [hi]
  have hdk : 2 ^ d * (y.k / 2 ^ d) = y.k := by
    have := Nat.div_add_mod y.k (2 ^ d); omega
  have hpd : 2 ^ d * 2 ^ (p - d) = 2 ^ p := by rw [← Nat.pow_add, Nat.add_sub_cancel' hdp]
  simp only [val, he, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
  rw [Nat.mul_add, Nat.mul_add, hpd, hdk]

theorem mb_shift {p d j : Nat} (y : Flt) (s : Bool) (hdj : d < j) (hjp : j ≤ p) :
    mb p ⟨s, d, 2 ^ (p - d) + y.k / 2 ^ d⟩ j = mb p y (j - d) := by
  unfold mb
  simp only
  rw [Nat.testBit_two_pow_add_gt (by omega), Nat.testBit_div_two_pow,
    show p - j + d = p - (j - d) by omega]
  simp [show 1 ≤ j by omega, hjp, show 1 ≤ j - d by omega, show j - d ≤ p by omega]

theorem mb_marker {p a : Nat} (s : Bool) (ha1 : 1 ≤ a) (ha2 : a ≤ p) (j : Nat) :
    mb p ⟨s, a, 2 ^ (p - a) + 0 / 2 ^ a⟩ j = decide (j = a) := by
  unfold mb
  simp only [Nat.zero_div, Nat.add_zero, Nat.testBit_two_pow]
  by_cases h : j = a
  · subst h; simp [ha1, ha2]
  · by_cases h' : 1 ≤ j ∧ j ≤ p
    · simp [h']; omega
    · simp [h']; omega

end QFnnReach
