import QFnnReachBridge

/-!
# Generalized output bridge

`phi2_iff` of `QFnnReachBridge` fixes one `Arith` for the whole network. Here the outputs are an
arbitrary function `out`, and each neuron is only required to be realised by *some* `Arith`
(possibly a different one per neuron). This is what position-dependent rounding (the paper's
fold semantics) needs: exact on representable results, arbitrary (and neuron-dependent) otherwise.
The proof is the proof of `phi2_iff` with `outputs A (netL T M) xs` replaced by `out`.
-/

namespace QFnnReach

theorem phi2_iff_out {p W N E T M : Nat} {H V : Nat → Nat → Bool} {init : List Nat}
    {ex : Nat → Nat} (out : Nat → Flt) (xs : Nat → Flt)
    (hW : 1 ≤ W) (hN : N = W * W) (hp : p = N + W) (hpE : p < 2 ^ E)
    (hM : M = init.length + 4) (hm : init.length ≤ W) (hT : ∀ t ∈ init, t < T)
    (hex0 : ex 0 = 1) (hex1 : ex 1 = W) (hex2 : ex 2 = N) (hex3 : ex 3 = p)
    (hexc : ∀ c, ex (4 + c) = c + 1)
    (hwf : ∀ v, v < 7 + 3 * T + M → (xs v).wf p E)
    (hJ : xs 0 = ⟨false, 0, 0⟩)
    (hfree : ∀ u, u < 6 + 3 * T → (xs (u + 1)).s = false ∧ (xs (u + 1)).e = 0)
    (hX : ∀ i, i < M → xs (7 + 3 * T + i) = ⟨false, ex i, 0⟩)
    (hout : ∀ v, v < 7 + 3 * T + M + M + 3 + 2 * T →
      ∃ A : Arith p E, out v = (netFn T M v).eval A xs) :
    (phi2F T E (7 + 3 * T + M) (7 + 3 * T + M + M) H V init).holds (1 + E + p)
        (fun v i => bit p E (out v) i) ↔
      GoodP p W N T H V init (fun v j => mb p (xs v) j) := by
  have hNW : W ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left W hW
  have hWp : W < p := by omega
  have hEp : ∀ a, a ≤ p → a < 2 ^ E := fun a ha => by omega
  have hexr : ∀ i, i < M → 1 ≤ ex i ∧ ex i ≤ p := by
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
  have hfr : ∀ v, 1 ≤ v → v < 7 + 3 * T → (xs v).s = false ∧ (xs v).e = 0 := by
    intro v h1 h2
    have := hfree (v - 1) (by omega)
    rwa [show v - 1 + 1 = v by omega] at this
  have hsgn : ∀ v, v < 7 + 3 * T + M → (xs v).s = false := by
    intro v hv
    by_cases h0 : v = 0
    · subst h0; rw [hJ]
    by_cases h1 : v < 7 + 3 * T
    · exact (hfr v (by omega) h1).1
    · have := hX (v - (7 + 3 * T)) (by omega)
      rw [show 7 + 3 * T + (v - (7 + 3 * T)) = v by omega] at this
      rw [this]
  -- the outputs
  have ocopy : ∀ v, v < 7 + 3 * T + M → out v = xs v := by
    intro v hv
    obtain ⟨A, h⟩ := hout v (by omega)
    rw [h]
    unfold netFn
    rw [ifP hv]
    exact A.copy_exact _ (hsgn v hv) (hwf v hv)
  have omark : ∀ i, i < M → out (7 + 3 * T + M + i) =
      ⟨false, ex i, 2 ^ (p - ex i) + 0 / 2 ^ ex i⟩ := by
    intro i hi
    obtain ⟨A, h⟩ := hout (7 + 3 * T + M + i) (by omega)
    rw [h]
    unfold netFn
    rw [ifN (by omega), ifP (by omega), show 7 + 3 * T + M + i - (7 + 3 * T + M) = i by omega]
    simp only [Neuron.eval]
    rw [hX i hi, hJ]
    exact shift_exact A ⟨false, 0, 0⟩ (ex i) rfl rfl (Nat.two_pow_pos p)
      (fun _ _ => Nat.zero_testBit _) (hexr i hi).1 (hexr i hi).2 (hEp _ (hexr i hi).2)
  have mmark : ∀ i, i < M → ∀ j,
      mb p (out (7 + 3 * T + M + i)) j = decide (j = ex i) := by
    intro i hi j
    rw [omark i hi]
    exact mb_marker false (hexr i hi).1 (hexr i hi).2 j
  have X0 : xs (7 + 3 * T) = ⟨false, 1, 0⟩ := by
    have := hX 0 (by omega); rwa [Nat.add_zero, hex0] at this
  have X1 : xs (7 + 3 * T + 1) = ⟨false, W, 0⟩ := by
    have := hX 1 (by omega); rwa [hex1] at this
  have oZ0 : ∃ A : Arith p E, out (7 + 3 * T + M + M) = A.addR ⟨false, 1, 0⟩ (xs 2) := by
    obtain ⟨A, h⟩ := hout (7 + 3 * T + M + M) (by omega)
    refine ⟨A, ?_⟩
    rw [h]
    unfold netFn
    rw [ifN (by omega), ifN (by omega), ifP rfl]
    simp only [Neuron.eval]; rw [X0]
  have oZ1 : ∃ A : Arith p E, out (7 + 3 * T + M + M + 1) = A.addR ⟨false, 1, 0⟩ (xs 4) := by
    obtain ⟨A, h⟩ := hout (7 + 3 * T + M + M + 1) (by omega)
    refine ⟨A, ?_⟩
    rw [h]
    unfold netFn
    rw [ifN (by omega), ifN (by omega), ifN (by omega), ifP rfl]
    simp only [Neuron.eval]; rw [X0]
  have oZ2 : ∃ A : Arith p E, out (7 + 3 * T + M + M + 2) = A.addR ⟨false, W, 0⟩ (xs 6) := by
    obtain ⟨A, h⟩ := hout (7 + 3 * T + M + M + 2) (by omega)
    refine ⟨A, ?_⟩
    rw [h]
    unfold netFn
    rw [ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega), ifP rfl]
    simp only [Neuron.eval]; rw [X1]
  have oZh : ∀ t, t < T → ∃ A : Arith p E, out (7 + 3 * T + M + M + 3 + 2 * t) =
      A.addR ⟨false, 1, 0⟩ (xs (8 + 3 * t)) := by
    intro t ht
    obtain ⟨A, h⟩ := hout (7 + 3 * T + M + M + 3 + 2 * t) (by omega)
    refine ⟨A, ?_⟩
    rw [h]
    unfold netFn
    rw [ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega),
      ifP (by omega),
      show 8 + 3 * ((7 + 3 * T + M + M + 3 + 2 * t - (7 + 3 * T + M + M + 3)) / 2) = 8 + 3 * t
        by omega]
    simp only [Neuron.eval]; rw [X0]
  have oZv : ∀ t, t < T → ∃ A : Arith p E, out (7 + 3 * T + M + M + 4 + 2 * t) =
      A.addR ⟨false, W, 0⟩ (xs (9 + 3 * t)) := by
    intro t ht
    obtain ⟨A, h⟩ := hout (7 + 3 * T + M + M + 4 + 2 * t) (by omega)
    refine ⟨A, ?_⟩
    rw [h]
    unfold netFn
    rw [ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega),
      ifN (by omega),
      show 9 + 3 * ((7 + 3 * T + M + M + 4 + 2 * t - (7 + 3 * T + M + M + 3)) / 2) = 9 + 3 * t
        by omega]
    simp only [Neuron.eval]; rw [X1]
  obtain ⟨A0, oZ0⟩ := oZ0
  obtain ⟨A1, oZ1⟩ := oZ1
  obtain ⟨A2, oZ2⟩ := oZ2
  -- abbreviations for the head/tail side conditions
  have head1 : ∀ j, 1 ≤ j → j ≤ p →
      (Term.var (7 + 3 * T + M + 0)).evM (fun v => mb p (out v) j) (E + j) =
        decide (j ≤ 1) := by
    intro j h1 _; simp only [Term.evM]; rw [mmark 0 (by omega) j, hex0]; exact dd (by omega)
  have tail1 : ∀ j, 1 ≤ j → j ≤ p →
      (Term.var (7 + 3 * T + M + 3)).evM (fun v => mb p (out v) j) (E + j) =
        decide (p - 1 < j) := by
    intro j _ h2; simp only [Term.evM]; rw [mmark 3 (by omega) j, hex3]; exact dd (by omega)
  have headW : (∀ j, 1 ≤ j → j ≤ p → mb p (xs 1) j = decide (j ≤ W)) → ∀ j, 1 ≤ j → j ≤ p →
      (Term.var 1).evM (fun v => mb p (out v) j) (E + j) = decide (j ≤ W) := by
    intro h j h1 h2; simp only [Term.evM]; rw [ocopy 1 (by omega), h j h1 h2]
  have tailW : (∀ j, 1 ≤ j → j ≤ p → mb p (xs 3) j = decide (N < j)) → ∀ j, 1 ≤ j → j ≤ p →
      (Term.var 3).evM (fun v => mb p (out v) j) (E + j) =
        decide (p - W < j) := by
    intro h j h1 h2; simp only [Term.evM]; rw [ocopy 3 (by omega), h j h1 h2]; exact dd (by omega)
  -- the atoms
  have S1 := sp_iff A0 out 1 2 (7 + 3 * T + M + M) 1 _ _ (xs 2)
    (hfr 2 (by omega) (by omega)).1 (hfr 2 (by omega) (by omega)).2 (hwf 2 (by omega)).2
    (ocopy 2 (by omega)) oZ0 (Nat.le_refl 1) (by omega) (hEp 1 (by omega)) head1 tail1
  rw [ocopy 1 (by omega)] at S1
  have S2 := sp_iff A1 out 3 4 (7 + 3 * T + M + M + 1) 1 _ _ (xs 4)
    (hfr 4 (by omega) (by omega)).1 (hfr 4 (by omega) (by omega)).2 (hwf 4 (by omega)).2
    (ocopy 4 (by omega)) oZ1 (Nat.le_refl 1) (by omega) (hEp 1 (by omega)) head1 tail1
  rw [ocopy 3 (by omega)] at S2
  have S3 := fun hU hP => sp_iff A2 out 5 6 (7 + 3 * T + M + M + 2) W _ _
    (xs 6) (hfr 6 (by omega) (by omega)).1 (hfr 6 (by omega) (by omega)).2 (hwf 6 (by omega)).2
    (ocopy 6 (by omega)) oZ2 hW (by omega) (hEp W (by omega)) (headW hU) (tailW hP)
  have X1a : (eqM E (Term.xor (.var 1) (.var 2)) (.var (7 + 3 * T + M + 1))).holds (1 + E + p)
      (fun v i => bit p E (out v) i) ↔
      ∀ j, 1 ≤ j → j ≤ p → bx (mb p (xs 1) j) (mb p (xs 2) j) = decide (j = W) := by
    apply eqM_congr; intro j _ _
    simp only [Term.xor, Term.evM]
    rw [ocopy 1 (by omega), ocopy 2 (by omega), mmark 1 (by omega) j, hex1]
    rfl
  have X2a : (eqM E (Term.xor (.var 3) (.var 4))
      (Term.xor (.var (7 + 3 * T + M + 2)) (.var (7 + 3 * T + M + 3)))).holds (1 + E + p)
      (fun v i => bit p E (out v) i) ↔
      ∀ j, 1 ≤ j → j ≤ p → bx (mb p (xs 3) j) (mb p (xs 4) j) =
        bx (decide (j = N)) (decide (j = p)) := by
    apply eqM_congr; intro j _ _
    simp only [Term.xor, Term.evM]
    rw [ocopy 3 (by omega), ocopy 4 (by omega), mmark 2 (by omega) j, mmark 3 (by omega) j,
      hex2, hex3]
    rfl
  have X3a : (eqM E (.var 5) (.or (.var 6) (.var (7 + 3 * T + M + 2)))).holds (1 + E + p)
      (fun v i => bit p E (out v) i) ↔
      ∀ j, 1 ≤ j → j ≤ p → mb p (xs 5) j = (mb p (xs 6) j || decide (j = N)) := by
    apply eqM_congr; intro j _ _
    simp only [Term.evM]
    rw [ocopy 5 (by omega), ocopy 6 (by omega), mmark 2 (by omega) j, hex2]
  have X4a : (eqM E (.and (.var 5) (.var 3)) (.const 0)).holds (1 + E + p)
      (fun v i => bit p E (out v) i) ↔
      ∀ j, 1 ≤ j → j ≤ p → (mb p (xs 5) j && mb p (xs 3) j) = false := by
    apply eqM_congr; intro j _ _
    simp only [Term.evM, Nat.zero_testBit]
    rw [ocopy 5 (by omega), ocopy 3 (by omega)]
  have COV : (eqM E (.or (orRange T (fun s => .var (7 + 3 * s))) (.var 3)) (.not (.const 0))).holds
      (1 + E + p) (fun v i => bit p E (out v) i) ↔
      ∀ j, 1 ≤ j → j ≤ p → (∃ s, s < T ∧ mb p (xs (7 + 3 * s)) j = true) ∨ mb p (xs 3) j = true := by
    apply eqM_congr; intro j _ _
    simp only [Term.evM, Nat.zero_testBit, Bool.not_false, Bool.or_eq_true, evM_orRange]
    rw [ocopy 3 (by omega)]
    constructor
    · rintro (⟨s, hs, h⟩ | h)
      · left; refine ⟨s, hs, ?_⟩; rwa [ocopy (7 + 3 * s) (by omega)] at h
      · right; exact h
    · rintro (⟨s, hs, h⟩ | h)
      · left; refine ⟨s, hs, ?_⟩; rwa [ocopy (7 + 3 * s) (by omega)]
      · right; exact h
  have TB : ∀ t, t < T →
      (∀ j, 1 ≤ j → j ≤ p → mb p (xs 1) j = decide (j ≤ W)) →
      (∀ j, 1 ≤ j → j ≤ p → mb p (xs 3) j = decide (N < j)) →
      (((eqM E (.and (.var (7 + 3 * t)) (.var 3)) (.const 0)).holds (1 + E + p)
          (fun v i => bit p E (out v) i) ∧
        (spF E (7 + 3 * t) (8 + 3 * t) (7 + 3 * T + M + M + 3 + 2 * t)
          (.var (7 + 3 * T + M + 0)) (.var (7 + 3 * T + M + 3))).holds (1 + E + p)
          (fun v i => bit p E (out v) i) ∧
        (spF E (7 + 3 * t) (9 + 3 * t) (7 + 3 * T + M + M + 4 + 2 * t) (.var 1) (.var 3)).holds
          (1 + E + p) (fun v i => bit p E (out v) i)) ↔
      ((∀ j, 1 ≤ j → j ≤ p → (mb p (xs (7 + 3 * t)) j && mb p (xs 3) j) = false) ∧
        SPsem p 1 (mb p (xs (8 + 3 * t))) (mb p (xs (7 + 3 * t))) ∧
        SPsem p W (mb p (xs (9 + 3 * t))) (mb p (xs (7 + 3 * t))))) := by
    intro t ht hU hP
    obtain ⟨Ah, oh⟩ := oZh t ht
    obtain ⟨Av, ov⟩ := oZv t ht
    apply and_congr
    · apply eqM_congr; intro j _ _
      simp only [Term.evM, Nat.zero_testBit]
      rw [ocopy (7 + 3 * t) (by omega), ocopy 3 (by omega)]
    apply and_congr
    · rw [sp_iff Ah out _ _ _ 1 _ _ (xs (8 + 3 * t))
        (hfr _ (by omega) (by omega)).1 (hfr _ (by omega) (by omega)).2 (hwf _ (by omega)).2
        (ocopy _ (by omega)) oh (Nat.le_refl 1) (by omega) (hEp 1 (by omega))
        head1 tail1, ocopy (7 + 3 * t) (by omega)]
    · rw [sp_iff Av out _ _ _ W _ _ (xs (9 + 3 * t))
        (hfr _ (by omega) (by omega)).1 (hfr _ (by omega) (by omega)).2 (hwf _ (by omega)).2
        (ocopy _ (by omega)) ov hW (by omega) (hEp W (by omega))
        (headW hU) (tailW hP), ocopy (7 + 3 * t) (by omega)]
  have PR : ∀ t, t < T → ∀ s, s < T →
      (((if t = s then trueF else
          eqM E (.and (.var (7 + 3 * t)) (.var (7 + 3 * s))) (.const 0)).holds (1 + E + p)
          (fun v i => bit p E (out v) i) ∧
        (if H t s = true then trueF else
          eqM E (.and (.and (.var (7 + 3 * t)) (.var (8 + 3 * s))) (.not (.var 5))) (.const 0)).holds
          (1 + E + p) (fun v i => bit p E (out v) i) ∧
        (if V t s = true then trueF else
          eqM E (.and (.var (7 + 3 * t)) (.var (9 + 3 * s))) (.const 0)).holds (1 + E + p)
          (fun v i => bit p E (out v) i)) ↔
      ((t ≠ s → ∀ j, 1 ≤ j → j ≤ p → (mb p (xs (7 + 3 * t)) j && mb p (xs (7 + 3 * s)) j) = false) ∧
        (H t s = false → ∀ j, 1 ≤ j → j ≤ p →
          (mb p (xs (7 + 3 * t)) j && mb p (xs (8 + 3 * s)) j && !mb p (xs 5) j) = false) ∧
        (V t s = false → ∀ j, 1 ≤ j → j ≤ p →
          (mb p (xs (7 + 3 * t)) j && mb p (xs (9 + 3 * s)) j) = false))) := by
    intro t ht s hs
    apply and_congr
    · apply holds_ite
      apply eqM_congr; intro j _ _
      simp only [Term.evM, Nat.zero_testBit]
      rw [ocopy (7 + 3 * t) (by omega), ocopy (7 + 3 * s) (by omega)]
    apply and_congr
    · apply holds_iteB
      apply eqM_congr; intro j _ _
      simp only [Term.evM, Nat.zero_testBit]
      rw [ocopy (7 + 3 * t) (by omega), ocopy (8 + 3 * s) (by omega), ocopy 5 (by omega)]
    · apply holds_iteB
      apply eqM_congr; intro j _ _
      simp only [Term.evM, Nat.zero_testBit]
      rw [ocopy (7 + 3 * t) (by omega), ocopy (9 + 3 * s) (by omega)]
  have INI : ∀ c, c < init.length →
      ((eqM E (.and (.var (7 + 3 * init.getD c 0)) (.var (7 + 3 * T + M + (4 + c))))
          (.var (7 + 3 * T + M + (4 + c)))).holds (1 + E + p)
          (fun v i => bit p E (out v) i) ↔
        ∀ j, 1 ≤ j → j ≤ p →
          (mb p (xs (7 + 3 * init.getD c 0)) j && decide (j = c + 1)) = decide (j = c + 1)) := by
    intro c hc
    have hg : init.getD c 0 < T := by
      have : init.getD c 0 = init[c] := by simp [List.getD_eq_getElem?_getD, hc]
      rw [this]; exact hT _ (List.getElem_mem hc)
    apply eqM_congr; intro j _ _
    simp only [Term.evM]
    rw [ocopy (7 + 3 * init.getD c 0) (by omega), mmark (4 + c) (by omega) j, hexc]
  -- assemble
  simp only [phi2F, Fml.holds, holds_allRange]
  constructor
  · rintro ⟨⟨s1, x1⟩, ⟨s2, x2⟩, ⟨s3, x3, x4⟩, cov, tb, pr, ini⟩
    have g1 := S1.mp s1
    have gx1 := X1a.mp x1
    have g2 := S2.mp s2
    have gx2 := X2a.mp x2
    have mUH := mask_UH hWp g1 gx1
    have mUP := mask_UP (by omega) g2 gx2
    refine ⟨⟨g1, gx1⟩, ⟨g2, gx2⟩, ⟨?_, X3a.mp x3, X4a.mp x4⟩, COV.mp cov,
      fun t ht => (TB t ht mUH mUP).mp (tb t ht), fun t ht s hs => (PR t ht s hs).mp (pr t ht s hs),
      fun c hc => (INI c hc).mp (ini c hc)⟩
    have := (S3 mUH mUP).mp s3
    rwa [ocopy 5 (by omega)] at this
  · rintro ⟨⟨g1, gx1⟩, ⟨g2, gx2⟩, ⟨g3, gx3, gx4⟩, gcov, gtb, gpr, gini⟩
    have mUH := mask_UH hWp g1 gx1
    have mUP := mask_UP (by omega) g2 gx2
    refine ⟨⟨S1.mpr g1, X1a.mpr gx1⟩, ⟨S2.mpr g2, X2a.mpr gx2⟩, ⟨?_, X3a.mpr gx3, X4a.mpr gx4⟩,
      COV.mpr gcov, fun t ht => (TB t ht mUH mUP).mpr (gtb t ht),
      fun t ht s hs => (PR t ht s hs).mpr (gpr t ht s hs), fun c hc => (INI c hc).mpr (gini c hc)⟩
    apply (S3 mUH mUP).mpr
    rw [ocopy 5 (by omega)]
    exact g3

end QFnnReach
