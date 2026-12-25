import QFnnReachBridge

/-!
# NEXPTIME-hardness of `Reach(F, BV)` for general floating point: correctness of the reduction

Module layout:
* `QFnnReachDefs`   — floats, word layout `bit`, BV syntax/semantics, `Arith`, `Inst`, `Inst.Sat`,
                      `TilingInst`, and the explicit reduction `reduce`;
* `QFnnReachBits`   — bit-level lemmas, pinning lemmas, the exact shift lemma;
* `QFnnReachPure`   — mask derivations, reading off a tiling, the intended witness;
* `QFnnReachBridge` — BV semantics of each gadget over the network outputs;
* this file         — assembly: `reduction_correct`.
-/

namespace QFnnReach

theorem main_gen {p W N E T M : Nat} {H V : Nat → Nat → Bool} {init : List Nat} {ex : Nat → Nat}
    (A : Arith p E)
    (hW : 1 ≤ W) (hN : N = W * W) (hp : p = N + W) (hpE : p < 2 ^ E)
    (hM : M = init.length + 4) (hm : init.length ≤ W) (hT : ∀ t ∈ init, t < T)
    (hex0 : ex 0 = 1) (hex1 : ex 1 = W) (hex2 : ex 2 = N) (hex3 : ex 3 = p)
    (hexc : ∀ c, ex (4 + c) = c + 1) :
    (∃ xs : Nat → Flt, (∀ v, v < 7 + 3 * T + M → (xs v).wf p E) ∧
      (phi1F T M E ex).holds (1 + E + p) (fun v i => bit p E (xs v) i) ∧
      (phi2F T E (7 + 3 * T + M) (7 + 3 * T + M + M) H V init).holds (1 + E + p)
        (fun v i => bit p E (outputs A (netL T M) xs v) i)) ↔ SolvW W T H V init := by
  have hNW : W ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left W hW
  have hexE : ∀ i, i < M → ex i < 2 ^ E := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; rw [hex0]; omega
    by_cases h1 : i = 1
    · subst h1; rw [hex1]; omega
    by_cases h2 : i = 2
    · subst h2; rw [hex2]; omega
    by_cases h3 : i = 3
    · subst h3; rw [hex3]; omega
    rw [show i = 4 + (i - 4) by omega, hexc]; omega
  constructor
  · rintro ⟨xs, hwf, h1, h2⟩
    obtain ⟨hJ, hfree, hX⟩ := (phi1_iff xs hwf hexE).mp h1
    have g := (phi2_iff A xs hW hN hp hpE hM hm hT hex0 hex1 hex2 hex3 hexc hwf hJ hfree hX).mp h2
    exact good_solvable hW hN hp hm hT g
  · rintro ⟨τ, hτ, hinit, hH, hV⟩
    let xs : Nat → Flt := fun v =>
      ⟨false, if 7 + 3 * T ≤ v then ex (v - (7 + 3 * T)) else 0, kOf p (Pw p W N T τ v)⟩
    have hk0 : ∀ v, (v = 0 ∨ 7 + 3 * T ≤ v) → kOf p (Pw p W N T τ v) = 0 := by
      intro v hv
      unfold kOf
      apply natOfBits_false
      intro i
      simp [Pw, P0_out hv]
    have hwf : ∀ v, v < 7 + 3 * T + M → (xs v).wf p E := by
      intro v hv
      refine ⟨?_, kOf_lt p _⟩
      show (if 7 + 3 * T ≤ v then ex (v - (7 + 3 * T)) else 0) < 2 ^ E
      split
      · exact hexE _ (by omega)
      · exact Nat.two_pow_pos E
    have hJ : xs 0 = ⟨false, 0, 0⟩ := by
      show (⟨false, if 7 + 3 * T ≤ 0 then ex (0 - (7 + 3 * T)) else 0,
        kOf p (Pw p W N T τ 0)⟩ : Flt) = ⟨false, 0, 0⟩
      rw [hk0 0 (Or.inl rfl), ifN (by omega)]
    have hfree : ∀ u, u < 6 + 3 * T → (xs (u + 1)).s = false ∧ (xs (u + 1)).e = 0 := by
      intro u _
      refine ⟨rfl, ?_⟩
      show (if 7 + 3 * T ≤ u + 1 then ex (u + 1 - (7 + 3 * T)) else 0) = 0
      rw [ifN (by omega)]
    have hX : ∀ i, i < M → xs (7 + 3 * T + i) = ⟨false, ex i, 0⟩ := by
      intro i _
      show (⟨false, if 7 + 3 * T ≤ 7 + 3 * T + i then ex (7 + 3 * T + i - (7 + 3 * T)) else 0,
        kOf p (Pw p W N T τ (7 + 3 * T + i))⟩ : Flt) = ⟨false, ex i, 0⟩
      rw [hk0 _ (Or.inr (by omega)), ifP (by omega), show 7 + 3 * T + i - (7 + 3 * T) = i by omega]
    have hF : (fun v j => mb p (xs v) j) = Pw p W N T τ := by
      funext v j
      show mb p ⟨false, _, kOf p (Pw p W N T τ v)⟩ j = Pw p W N T τ v j
      rw [mb_kOf]
      unfold Pw
      cases decide (1 ≤ j ∧ j ≤ p) <;> rfl
    refine ⟨xs, hwf, (phi1_iff xs hwf hexE).mpr ⟨hJ, hfree, hX⟩, ?_⟩
    apply (phi2_iff A xs hW hN hp hpE hM hm hT hex0 hex1 hex2 hex3 hexc hwf hJ hfree hX).mpr
    rw [hF]
    exact complete_good hW hN hp hm hτ hinit hH hV

theorem four_pow (n : Nat) : 4 ^ n = 2 ^ n * 2 ^ n := by
  rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow]

theorem p_lt_two_pow_E (n : Nat) : 4 ^ n + 2 ^ n < 2 ^ (2 * n + 2) := by
  have h1 : 2 ^ (2 * n + 2) = (2 ^ 2) ^ n * 2 ^ 2 := by rw [Nat.pow_add, Nat.pow_mul]
  have h1' : (2 ^ 2) ^ n * 2 ^ 2 = 4 ^ n * 4 := rfl
  have h2 : 2 ^ n ≤ 4 ^ n := by rw [four_pow]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos n)
  have h3 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

theorem mkExp_add4 (n c : Nat) : mkExp n (4 + c) = c + 1 := by
  unfold mkExp
  rw [ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega)]
  omega

/-- **Main theorem.** For every tiling instance satisfying the side conditions and every
floating-point arithmetic `A` (arbitrary on inexact operations, exact on representable results),
the `Reach(F, BV)` instance `reduce I` is satisfiable iff `I` has a tiling. -/
theorem reduction_correct (I : TilingInst) (hI : I.wf) (A : Arith (reduce I).p (reduce I).E) :
    (reduce I).Sat A ↔ I.Solvable :=
  main_gen (W := 2 ^ I.n) (N := 4 ^ I.n) (M := I.init.length + 4) (ex := mkExp I.n)
    (T := I.T) (H := I.H) (V := I.V) (init := I.init) A
    Nat.one_le_two_pow (four_pow I.n) rfl (p_lt_two_pow_E I.n) rfl hI.1 hI.2
    (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp, reduce])
    (mkExp_add4 I.n)

end QFnnReach

#print axioms QFnnReach.reduction_correct
