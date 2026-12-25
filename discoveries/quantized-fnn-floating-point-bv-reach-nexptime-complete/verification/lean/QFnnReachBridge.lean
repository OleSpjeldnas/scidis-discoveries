import QFnnReachPure

/-!
# Semantic bridge: BV formulas over network outputs ↔ mantissa-position conditions

* `eqM_holds`: `(A | LOW) = (B | LOW)` holds iff `A` and `B` agree at every mantissa position.
* `sp_iff`: a shift pair holds iff `SPsem` (the shift neuron is forced exact by the tail atom).
* `phi1_iff`: the input spec pins `J`, the free inputs and the `X_a`.
* `phi2_iff`: the output spec holds iff `GoodP` of the input mantissas.
-/

namespace QFnnReach

/-- Term evaluation at word index `c` with a per-variable bit `ρ v`. -/
def Term.evM (ρ : Nat → Bool) (c : Nat) : Term → Bool
  | .var v => ρ v
  | .const k => k.testBit c
  | .not t => !(t.evM ρ c)
  | .and a b => a.evM ρ c && b.evM ρ c
  | .or a b => a.evM ρ c || b.evM ρ c

theorem ev_mant {p E j : Nat} (out : Nat → Flt) (h1 : 1 ≤ j) (h2 : j ≤ p) (t : Term) :
    t.ev (fun v i => bit p E (out v) i) (E + j) = t.evM (fun v => mb p (out v) j) (E + j) := by
  induction t with
  | var v => simp only [Term.ev, Term.evM]; exact bit_mant h1 h2 _
  | const c => rfl
  | not t ih => simp only [Term.ev, Term.evM, ih]
  | and a b iha ihb => simp only [Term.ev, Term.evM, iha, ihb]
  | or a b iha ihb => simp only [Term.ev, Term.evM, iha, ihb]

theorem eqM_holds {p E : Nat} (out : Nat → Flt) (a b : Term) :
    (eqM E a b).holds (1 + E + p) (fun v i => bit p E (out v) i) ↔
      ∀ j, 1 ≤ j → j ≤ p →
        a.evM (fun v => mb p (out v) j) (E + j) = b.evM (fun v => mb p (out v) j) (E + j) := by
  unfold eqM
  simp only [Fml.holds, Term.ev, testBit_LOW]
  constructor
  · intro h j h1 h2
    have := h (E + j) (by omega)
    rw [decide_eq_false (by omega : ¬ E + j < E + 1), Bool.or_false, Bool.or_false,
      ev_mant out h1 h2, ev_mant out h1 h2] at this
    exact this
  · intro h i hi
    by_cases hiE : i < E + 1
    · simp [hiE]
    · have := h (i - E) (by omega) (by omega)
      rw [← ev_mant out (by omega) (by omega), ← ev_mant out (by omega) (by omega),
        show E + (i - E) = i by omega] at this
      simp [hiE, this]

theorem eqM_congr {p E : Nat} (out : Nat → Flt) (a b : Term) (Q : Nat → Prop)
    (h : ∀ j, 1 ≤ j → j ≤ p →
      (a.evM (fun v => mb p (out v) j) (E + j) = b.evM (fun v => mb p (out v) j) (E + j) ↔ Q j)) :
    (eqM E a b).holds (1 + E + p) (fun v i => bit p E (out v) i) ↔ ∀ j, 1 ≤ j → j ≤ p → Q j := by
  rw [eqM_holds]
  exact forall_congr' fun j => imp_congr_right fun h1 => imp_congr_right fun h2 => h j h1 h2

theorem holds_trueF {l : Nat} {σ : Nat → Nat → Bool} : trueF.holds l σ := by
  intro i _; rfl

theorem holds_all {l : Nat} {σ : Nat → Nat → Bool} :
    ∀ fs : List Fml, (Fml.all fs).holds l σ ↔ ∀ f ∈ fs, f.holds l σ
  | [] => by simp only [Fml.all, List.not_mem_nil]; exact ⟨fun _ _ h => h.elim, fun _ => holds_trueF⟩
  | f :: fs => by simp [Fml.all, Fml.holds, holds_all fs]

theorem holds_allRange {l : Nat} {σ : Nat → Nat → Bool} {n : Nat} {f : Nat → Fml} :
    (allRange n f).holds l σ ↔ ∀ i, i < n → (f i).holds l σ := by
  simp [allRange, holds_all]

theorem holds_ite {l : Nat} {σ : Nat → Nat → Bool} {c : Prop} [Decidable c] {f : Fml} {Q : Prop}
    (h : f.holds l σ ↔ Q) : (if c then trueF else f).holds l σ ↔ (¬ c → Q) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ⟨fun _ h => (h trivial).elim, fun _ => holds_trueF⟩
  · simp only [hc, ↓reduceIte]; exact ⟨fun hf _ => h.mp hf, fun hq => h.mpr (hq id)⟩

theorem holds_iteB {l : Nat} {σ : Nat → Nat → Bool} {b : Bool} {f : Fml} {Q : Prop}
    (h : f.holds l σ ↔ Q) : (if b = true then trueF else f).holds l σ ↔ (b = false → Q) := by
  rw [holds_ite h]
  cases b <;> simp

theorem evM_orAll (ρ : Nat → Bool) (c : Nat) :
    ∀ ts : List Term, (Term.orAll ts).evM ρ c = true ↔ ∃ t ∈ ts, t.evM ρ c = true
  | [] => by simp [Term.orAll, Term.evM]
  | t :: ts => by simp [Term.orAll, Term.evM, evM_orAll ρ c ts]

theorem evM_orRange (ρ : Nat → Bool) (c n : Nat) (f : Nat → Term) :
    (orRange n f).evM ρ c = true ↔ ∃ s, s < n ∧ (f s).evM ρ c = true := by
  unfold orRange
  rw [evM_orAll]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact ⟨a, List.mem_range.mp ha, h⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨f s, List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩, h⟩

/-- The shift-pair gadget. -/
theorem sp_iff {p E : Nat} (A : Arith p E) (out : Nat → Flt) (a a' z d : Nat) (head tail : Term)
    (y : Flt) (hs : y.s = false) (he : y.e = 0) (hk : y.k < 2 ^ p)
    (ha' : out a' = y) (hz : out z = A.addR ⟨false, d, 0⟩ y)
    (hd1 : 1 ≤ d) (hdp : d ≤ p) (hdE : d < 2 ^ E)
    (hhead : ∀ j, 1 ≤ j → j ≤ p → head.evM (fun v => mb p (out v) j) (E + j) = decide (j ≤ d))
    (htail : ∀ j, 1 ≤ j → j ≤ p → tail.evM (fun v => mb p (out v) j) (E + j) = decide (p - d < j)) :
    (spF E a a' z head tail).holds (1 + E + p) (fun v i => bit p E (out v) i) ↔
      SPsem p d (mb p y) (mb p (out a)) := by
  unfold spF
  simp only [Fml.holds]
  rw [eqM_holds, eqM_holds]
  simp only [Term.evM, Nat.zero_testBit]
  have tail_iff : (∀ j, 1 ≤ j → j ≤ p →
      (mb p (out a') j && tail.evM (fun v => mb p (out v) j) (E + j)) = false) ↔
      (∀ j, 1 ≤ j → j ≤ p → p - d < j → mb p y j = false) := by
    rw [ha']
    constructor
    · intro h j h1 h2 h3
      have := h j h1 h2
      rw [htail j h1 h2] at this
      simpa [h3] using this
    · intro h j h1 h2
      rw [htail j h1 h2]
      by_cases h3 : p - d < j
      · simp [h j h1 h2 h3]
      · simp [h3]
  have zexact : (∀ j, 1 ≤ j → j ≤ p → p - d < j → mb p y j = false) →
      out z = ⟨false, d, 2 ^ (p - d) + y.k / 2 ^ d⟩ := by
    intro ht
    rw [hz]
    apply shift_exact A y d hs he hk _ hd1 hdp hdE
    intro i hi
    have := ht (p - i) (by omega) (by omega) (by omega)
    unfold mb at this
    rw [show p - (p - i) = i by omega] at this
    simpa [show 1 ≤ p - i by omega] using this
  constructor
  · rintro ⟨h1, h2⟩
    have ht := tail_iff.mp h1
    have hz' := zexact ht
    refine ⟨ht, ?_⟩
    intro i hi1 hi2
    have := h2 (i + d) (by omega) hi2
    rw [hhead _ (by omega) hi2, hz', mb_shift y false (by omega) hi2,
      show i + d - d = i by omega] at this
    simpa [show ¬ (i + d ≤ d) by omega] using this
  · rintro ⟨ht, hsh⟩
    refine ⟨tail_iff.mpr ht, ?_⟩
    have hz' := zexact ht
    intro j h1 h2
    rw [hhead j h1 h2]
    by_cases hjd : j ≤ d
    · simp [hjd]
    · rw [hz', mb_shift y false (by omega) h2, hsh (j - d) (by omega) (by omega),
        show j - d + d = j by omega]

/-! ## Input specification -/

theorem phi1_iff {p E T M : Nat} {ex : Nat → Nat} (xs : Nat → Flt)
    (hwf : ∀ v, v < 7 + 3 * T + M → (xs v).wf p E) (hexE : ∀ i, i < M → ex i < 2 ^ E) :
    (phi1F T M E ex).holds (1 + E + p) (fun v i => bit p E (xs v) i) ↔
      (xs 0 = ⟨false, 0, 0⟩ ∧
        (∀ u, u < 6 + 3 * T → (xs (u + 1)).s = false ∧ (xs (u + 1)).e = 0) ∧
        ∀ i, i < M → xs (7 + 3 * T + i) = ⟨false, ex i, 0⟩) := by
  simp only [phi1F, Fml.holds, holds_allRange, Term.ev]
  apply and_congr
  · have := pin_iff (a := 0) (hwf 0 (by omega)) (Nat.two_pow_pos E)
    rw [Nat.mul_zero] at this
    exact this
  apply and_congr
  · exact forall_congr' fun u => imp_congr_right fun _ => free_iff (hwf (u + 1) (by omega))
  · exact forall_congr' fun i => imp_congr_right fun hi => pin_iff (hwf _ (by omega)) (hexE i hi)

/-! ## Output specification -/

theorem phi2_iff {p W N E T M : Nat} {H V : Nat → Nat → Bool} {init : List Nat} {ex : Nat → Nat}
    (A : Arith p E) (xs : Nat → Flt)
    (hW : 1 ≤ W) (hN : N = W * W) (hp : p = N + W) (hpE : p < 2 ^ E)
    (hM : M = init.length + 4) (hm : init.length ≤ W) (hT : ∀ t ∈ init, t < T)
    (hex0 : ex 0 = 1) (hex1 : ex 1 = W) (hex2 : ex 2 = N) (hex3 : ex 3 = p)
    (hexc : ∀ c, ex (4 + c) = c + 1)
    (hwf : ∀ v, v < 7 + 3 * T + M → (xs v).wf p E)
    (hJ : xs 0 = ⟨false, 0, 0⟩)
    (hfree : ∀ u, u < 6 + 3 * T → (xs (u + 1)).s = false ∧ (xs (u + 1)).e = 0)
    (hX : ∀ i, i < M → xs (7 + 3 * T + i) = ⟨false, ex i, 0⟩) :
    (phi2F T E (7 + 3 * T + M) (7 + 3 * T + M + M) H V init).holds (1 + E + p)
        (fun v i => bit p E (outputs A (netL T M) xs v) i) ↔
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
  have hout : ∀ v, v < 7 + 3 * T + M + M + 3 + 2 * T →
      outputs A (netL T M) xs v = (netFn T M v).eval A xs := by
    intro v hv
    unfold outputs netL
    rw [List.getElem?_map, List.getElem?_range hv]
    rfl
  have ocopy : ∀ v, v < 7 + 3 * T + M → outputs A (netL T M) xs v = xs v := by
    intro v hv
    rw [hout v (by omega)]
    unfold netFn
    rw [ifP hv]
    exact A.copy_exact _ (hsgn v hv) (hwf v hv)
  have omark : ∀ i, i < M → outputs A (netL T M) xs (7 + 3 * T + M + i) =
      ⟨false, ex i, 2 ^ (p - ex i) + 0 / 2 ^ ex i⟩ := by
    intro i hi
    rw [hout _ (by omega)]
    unfold netFn
    rw [ifN (by omega), ifP (by omega), show 7 + 3 * T + M + i - (7 + 3 * T + M) = i by omega]
    simp only [Neuron.eval]
    rw [hX i hi, hJ]
    exact shift_exact A ⟨false, 0, 0⟩ (ex i) rfl rfl (Nat.two_pow_pos p)
      (fun _ _ => Nat.zero_testBit _) (hexr i hi).1 (hexr i hi).2 (hEp _ (hexr i hi).2)
  have mmark : ∀ i, i < M → ∀ j,
      mb p (outputs A (netL T M) xs (7 + 3 * T + M + i)) j = decide (j = ex i) := by
    intro i hi j
    rw [omark i hi]
    exact mb_marker false (hexr i hi).1 (hexr i hi).2 j
  have X0 : xs (7 + 3 * T) = ⟨false, 1, 0⟩ := by
    have := hX 0 (by omega); rwa [Nat.add_zero, hex0] at this
  have X1 : xs (7 + 3 * T + 1) = ⟨false, W, 0⟩ := by
    have := hX 1 (by omega); rwa [hex1] at this
  have oZ0 : outputs A (netL T M) xs (7 + 3 * T + M + M) = A.addR ⟨false, 1, 0⟩ (xs 2) := by
    rw [hout _ (by omega)]
    unfold netFn
    rw [ifN (by omega), ifN (by omega), ifP rfl]
    simp only [Neuron.eval]; rw [X0]
  have oZ1 : outputs A (netL T M) xs (7 + 3 * T + M + M + 1) = A.addR ⟨false, 1, 0⟩ (xs 4) := by
    rw [hout _ (by omega)]
    unfold netFn
    rw [ifN (by omega), ifN (by omega), ifN (by omega), ifP rfl]
    simp only [Neuron.eval]; rw [X0]
  have oZ2 : outputs A (netL T M) xs (7 + 3 * T + M + M + 2) = A.addR ⟨false, W, 0⟩ (xs 6) := by
    rw [hout _ (by omega)]
    unfold netFn
    rw [ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega), ifP rfl]
    simp only [Neuron.eval]; rw [X1]
  have oZh : ∀ t, t < T → outputs A (netL T M) xs (7 + 3 * T + M + M + 3 + 2 * t) =
      A.addR ⟨false, 1, 0⟩ (xs (8 + 3 * t)) := by
    intro t ht
    rw [hout _ (by omega)]
    unfold netFn
    rw [ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega),
      ifP (by omega),
      show 8 + 3 * ((7 + 3 * T + M + M + 3 + 2 * t - (7 + 3 * T + M + M + 3)) / 2) = 8 + 3 * t
        by omega]
    simp only [Neuron.eval]; rw [X0]
  have oZv : ∀ t, t < T → outputs A (netL T M) xs (7 + 3 * T + M + M + 4 + 2 * t) =
      A.addR ⟨false, W, 0⟩ (xs (9 + 3 * t)) := by
    intro t ht
    rw [hout _ (by omega)]
    unfold netFn
    rw [ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega),
      ifN (by omega),
      show 9 + 3 * ((7 + 3 * T + M + M + 4 + 2 * t - (7 + 3 * T + M + M + 3)) / 2) = 9 + 3 * t
        by omega]
    simp only [Neuron.eval]; rw [X1]
  -- abbreviations for the head/tail side conditions
  have head1 : ∀ j, 1 ≤ j → j ≤ p →
      (Term.var (7 + 3 * T + M + 0)).evM (fun v => mb p (outputs A (netL T M) xs v) j) (E + j) =
        decide (j ≤ 1) := by
    intro j h1 _; simp only [Term.evM]; rw [mmark 0 (by omega) j, hex0]; exact dd (by omega)
  have tail1 : ∀ j, 1 ≤ j → j ≤ p →
      (Term.var (7 + 3 * T + M + 3)).evM (fun v => mb p (outputs A (netL T M) xs v) j) (E + j) =
        decide (p - 1 < j) := by
    intro j _ h2; simp only [Term.evM]; rw [mmark 3 (by omega) j, hex3]; exact dd (by omega)
  have headW : (∀ j, 1 ≤ j → j ≤ p → mb p (xs 1) j = decide (j ≤ W)) → ∀ j, 1 ≤ j → j ≤ p →
      (Term.var 1).evM (fun v => mb p (outputs A (netL T M) xs v) j) (E + j) = decide (j ≤ W) := by
    intro h j h1 h2; simp only [Term.evM]; rw [ocopy 1 (by omega), h j h1 h2]
  have tailW : (∀ j, 1 ≤ j → j ≤ p → mb p (xs 3) j = decide (N < j)) → ∀ j, 1 ≤ j → j ≤ p →
      (Term.var 3).evM (fun v => mb p (outputs A (netL T M) xs v) j) (E + j) =
        decide (p - W < j) := by
    intro h j h1 h2; simp only [Term.evM]; rw [ocopy 3 (by omega), h j h1 h2]; exact dd (by omega)
  -- the atoms
  have S1 := sp_iff A (outputs A (netL T M) xs) 1 2 (7 + 3 * T + M + M) 1 _ _ (xs 2)
    (hfr 2 (by omega) (by omega)).1 (hfr 2 (by omega) (by omega)).2 (hwf 2 (by omega)).2
    (ocopy 2 (by omega)) oZ0 (Nat.le_refl 1) (by omega) (hEp 1 (by omega)) head1 tail1
  rw [ocopy 1 (by omega)] at S1
  have S2 := sp_iff A (outputs A (netL T M) xs) 3 4 (7 + 3 * T + M + M + 1) 1 _ _ (xs 4)
    (hfr 4 (by omega) (by omega)).1 (hfr 4 (by omega) (by omega)).2 (hwf 4 (by omega)).2
    (ocopy 4 (by omega)) oZ1 (Nat.le_refl 1) (by omega) (hEp 1 (by omega)) head1 tail1
  rw [ocopy 3 (by omega)] at S2
  have S3 := fun hU hP => sp_iff A (outputs A (netL T M) xs) 5 6 (7 + 3 * T + M + M + 2) W _ _
    (xs 6) (hfr 6 (by omega) (by omega)).1 (hfr 6 (by omega) (by omega)).2 (hwf 6 (by omega)).2
    (ocopy 6 (by omega)) oZ2 hW (by omega) (hEp W (by omega)) (headW hU) (tailW hP)
  have X1a : (eqM E (Term.xor (.var 1) (.var 2)) (.var (7 + 3 * T + M + 1))).holds (1 + E + p)
      (fun v i => bit p E (outputs A (netL T M) xs v) i) ↔
      ∀ j, 1 ≤ j → j ≤ p → bx (mb p (xs 1) j) (mb p (xs 2) j) = decide (j = W) := by
    apply eqM_congr; intro j _ _
    simp only [Term.xor, Term.evM]
    rw [ocopy 1 (by omega), ocopy 2 (by omega), mmark 1 (by omega) j, hex1]
    rfl
  have X2a : (eqM E (Term.xor (.var 3) (.var 4))
      (Term.xor (.var (7 + 3 * T + M + 2)) (.var (7 + 3 * T + M + 3)))).holds (1 + E + p)
      (fun v i => bit p E (outputs A (netL T M) xs v) i) ↔
      ∀ j, 1 ≤ j → j ≤ p → bx (mb p (xs 3) j) (mb p (xs 4) j) =
        bx (decide (j = N)) (decide (j = p)) := by
    apply eqM_congr; intro j _ _
    simp only [Term.xor, Term.evM]
    rw [ocopy 3 (by omega), ocopy 4 (by omega), mmark 2 (by omega) j, mmark 3 (by omega) j,
      hex2, hex3]
    rfl
  have X3a : (eqM E (.var 5) (.or (.var 6) (.var (7 + 3 * T + M + 2)))).holds (1 + E + p)
      (fun v i => bit p E (outputs A (netL T M) xs v) i) ↔
      ∀ j, 1 ≤ j → j ≤ p → mb p (xs 5) j = (mb p (xs 6) j || decide (j = N)) := by
    apply eqM_congr; intro j _ _
    simp only [Term.evM]
    rw [ocopy 5 (by omega), ocopy 6 (by omega), mmark 2 (by omega) j, hex2]
  have X4a : (eqM E (.and (.var 5) (.var 3)) (.const 0)).holds (1 + E + p)
      (fun v i => bit p E (outputs A (netL T M) xs v) i) ↔
      ∀ j, 1 ≤ j → j ≤ p → (mb p (xs 5) j && mb p (xs 3) j) = false := by
    apply eqM_congr; intro j _ _
    simp only [Term.evM, Nat.zero_testBit]
    rw [ocopy 5 (by omega), ocopy 3 (by omega)]
  have COV : (eqM E (.or (orRange T (fun s => .var (7 + 3 * s))) (.var 3)) (.not (.const 0))).holds
      (1 + E + p) (fun v i => bit p E (outputs A (netL T M) xs v) i) ↔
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
          (fun v i => bit p E (outputs A (netL T M) xs v) i) ∧
        (spF E (7 + 3 * t) (8 + 3 * t) (7 + 3 * T + M + M + 3 + 2 * t)
          (.var (7 + 3 * T + M + 0)) (.var (7 + 3 * T + M + 3))).holds (1 + E + p)
          (fun v i => bit p E (outputs A (netL T M) xs v) i) ∧
        (spF E (7 + 3 * t) (9 + 3 * t) (7 + 3 * T + M + M + 4 + 2 * t) (.var 1) (.var 3)).holds
          (1 + E + p) (fun v i => bit p E (outputs A (netL T M) xs v) i)) ↔
      ((∀ j, 1 ≤ j → j ≤ p → (mb p (xs (7 + 3 * t)) j && mb p (xs 3) j) = false) ∧
        SPsem p 1 (mb p (xs (8 + 3 * t))) (mb p (xs (7 + 3 * t))) ∧
        SPsem p W (mb p (xs (9 + 3 * t))) (mb p (xs (7 + 3 * t))))) := by
    intro t ht hU hP
    apply and_congr
    · apply eqM_congr; intro j _ _
      simp only [Term.evM, Nat.zero_testBit]
      rw [ocopy (7 + 3 * t) (by omega), ocopy 3 (by omega)]
    apply and_congr
    · rw [sp_iff A (outputs A (netL T M) xs) _ _ _ 1 _ _ (xs (8 + 3 * t))
        (hfr _ (by omega) (by omega)).1 (hfr _ (by omega) (by omega)).2 (hwf _ (by omega)).2
        (ocopy _ (by omega)) (oZh t ht) (Nat.le_refl 1) (by omega) (hEp 1 (by omega))
        head1 tail1, ocopy (7 + 3 * t) (by omega)]
    · rw [sp_iff A (outputs A (netL T M) xs) _ _ _ W _ _ (xs (9 + 3 * t))
        (hfr _ (by omega) (by omega)).1 (hfr _ (by omega) (by omega)).2 (hwf _ (by omega)).2
        (ocopy _ (by omega)) (oZv t ht) hW (by omega) (hEp W (by omega))
        (headW hU) (tailW hP), ocopy (7 + 3 * t) (by omega)]
  have PR : ∀ t, t < T → ∀ s, s < T →
      (((if t = s then trueF else
          eqM E (.and (.var (7 + 3 * t)) (.var (7 + 3 * s))) (.const 0)).holds (1 + E + p)
          (fun v i => bit p E (outputs A (netL T M) xs v) i) ∧
        (if H t s = true then trueF else
          eqM E (.and (.and (.var (7 + 3 * t)) (.var (8 + 3 * s))) (.not (.var 5))) (.const 0)).holds
          (1 + E + p) (fun v i => bit p E (outputs A (netL T M) xs v) i) ∧
        (if V t s = true then trueF else
          eqM E (.and (.var (7 + 3 * t)) (.var (9 + 3 * s))) (.const 0)).holds (1 + E + p)
          (fun v i => bit p E (outputs A (netL T M) xs v) i)) ↔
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
          (fun v i => bit p E (outputs A (netL T M) xs v) i) ↔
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
