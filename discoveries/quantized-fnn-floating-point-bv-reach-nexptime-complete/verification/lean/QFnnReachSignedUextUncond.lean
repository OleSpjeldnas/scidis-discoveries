import QFnnReachSignedUext

namespace QFnnReach

/-! ## 10. MSB-first literals, every unsigned-extended encoding, no `hU1`

`reduceMSB` needs `hU1` only because the `U` pin masks the exponent with
`expT (2^(E-1) - 1)`, which leaves the top exponent bit `e_{E-1}` (word index `E`) open.
`reduceMSBUext` appends one constant-bias neuron `relu(0 + 1/2)` (the paper's `1/2` parameter)
and one BV conjunct `(U & (Half & ¬expT (2^(E-1) - 1))) = 0`. The word of `1/2 = 2^(-1)` has
exponent field `code (-1) ∈ [2^(E-1), 2^E)`, so `Half & ¬expT (2^(E-1) - 1)` is exactly the
top-exponent-bit mask, and the conjunct says `code U.e < 2^(E-1)`: `U` has a non-negative
exponent for every `UnsignedExtEnc E`. -/

/-! ### Largest BV literal -/

def Term.maxConst : Term → Nat
  | .var _ => 0
  | .const c => c
  | .not t => t.maxConst
  | .and a b => max a.maxConst b.maxConst
  | .or a b => max a.maxConst b.maxConst

def Fml.maxConst : Fml → Nat
  | .eq a b => max a.maxConst b.maxConst
  | .neg f => f.maxConst
  | .conj f g => max f.maxConst g.maxConst

theorem Term.maxConst_le {B : Nat} : ∀ t : Term, (∀ c ∈ t.consts, c ≤ B) → t.maxConst ≤ B
  | .var _, _ => Nat.zero_le _
  | .const c, h => h c (by simp [Term.consts])
  | .not t, h => Term.maxConst_le t h
  | .and a b, h => Nat.max_le.mpr ⟨Term.maxConst_le a fun c hc => h c (List.mem_append_left _ hc),
      Term.maxConst_le b fun c hc => h c (List.mem_append_right _ hc)⟩
  | .or a b, h => Nat.max_le.mpr ⟨Term.maxConst_le a fun c hc => h c (List.mem_append_left _ hc),
      Term.maxConst_le b fun c hc => h c (List.mem_append_right _ hc)⟩

theorem Fml.maxConst_le {B : Nat} : ∀ f : Fml, f.allConsts (· ≤ B) → f.maxConst ≤ B
  | .eq a b, h => Nat.max_le.mpr ⟨Term.maxConst_le a fun c hc => h c (List.mem_append_left _ hc),
      Term.maxConst_le b fun c hc => h c (List.mem_append_right _ hc)⟩
  | .neg f, h => Fml.maxConst_le f h
  | .conj f g, h => Nat.max_le.mpr ⟨Fml.maxConst_le f fun c hc => h c (List.mem_append_left _ hc),
      Fml.maxConst_le g fun c hc => h c (List.mem_append_right _ hc)⟩

/-! ### Networks with a constant `1/2` neuron -/

/-- A `SignedArith` that also rounds the bias `1/2`; for `E ≥ 3`, `1/2 = 2^(-1)` is an exact §2
float (`-(2^(E-1) - 2) ≤ -1 < 2^(E-1)`). -/
structure SignedArithH (p E : Nat) extends SignedArith p E where
  quantHalf : FZS
  quantHalf_exact : 3 ≤ E → quantHalf = .flt false (-1) 0

inductive NeuronGH
  | ofG (nr : NeuronG)
  /-- `relu(Σ 0·x_j + 1/2)`. -/
  | constHalf

def paperNeuronGH {p E : Nat} (R : SignedArithH p E) (L : List Nat) :
    NeuronGH → (Nat → FZS) → FZS
  | .ofG nr, xs => paperNeuronGS R.toSignedArith L nr xs
  | .constHalf, xs =>
    reluS (R.add (L.foldl (fun acc j => R.add acc (R.mul (R.quant 0) (xs j))) (R.quant 0))
      R.quantHalf)

structure InstGH where
  p : Nat
  E : Nat
  d : Nat
  net : List NeuronGH
  phi1 : Fml
  phi2 : Fml

/-- `Reach(F, BV)` over the signed §2 domain with MSB-first literals (`Fml.holdsMSB`). -/
def InstGH.SatSignedMSB (inst : InstGH) (enc : ExpEnc inst.E) (R : SignedArithH inst.p inst.E)
    (ord : Nat → List Nat) : Prop :=
  ∃ xs : Nat → FZS, (∀ v, v < inst.d → (xs v).wf inst.p inst.E) ∧
    inst.phi1.holdsMSB (1 + inst.E + inst.p) (fun v i => (xs v).word inst.p inst.E enc i) ∧
    inst.phi2.holdsMSB (1 + inst.E + inst.p)
      (fun v i => (paperNeuronGH R (ord v) (inst.net.getD v (.ofG (.constB 0))) xs).word
        inst.p inst.E enc i)

theorem constHalf_eval {p E d : Nat} (R : SignedArithH p E) (hE : 3 ≤ E) {L : List Nat}
    (hL : L.Perm (List.range d)) (xs : Nat → FZS) (hxw : ∀ j, j < d → (xs j).wf p E) :
    paperNeuronGH R L .constHalf xs = .flt false (-1) 0 := by
  have hfold : ∀ L' : List Nat, (∀ j ∈ L', (xs j).wf p E) →
      L'.foldl (fun acc j => R.add acc (R.mul FZS.zero (xs j))) FZS.zero = FZS.zero := by
    intro L'
    induction L' with
    | nil => intro _; rfl
    | cons j L' ih =>
      intro h
      rw [List.foldl_cons, mul_zero_S R.toSignedArith (h j (List.mem_cons_self ..)),
        add_zero_S R.toSignedArith (show FZS.zero.wf p E from trivial)]
      exact ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj')
  have h4 : 4 ≤ 2 ^ (E - 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ E - 1 by omega); simpa using this
  have hw : (FZS.flt false (-1) 0).wf p E := by
    refine ⟨?_, ?_, Nat.two_pow_pos p⟩ <;> rw [ipow2] <;> omega
  simp only [paperNeuronGH, quant_zero_S R.toSignedArith]
  rw [hfold L (fun j hj => hxw j (List.mem_range.mp (hL.mem_iff.mp hj))),
    R.quantHalf_exact hE, zero_add_S R.toSignedArith hw]
  rfl

/-! ### The top-exponent-bit conjunct -/

/-- `(U & (Half & ¬X)) = 0` with `Half` carrying exponent field `ch ∈ [H, 2^E)` and
`X = 2^(E-1) - 1` in the exponent field holds iff `U`'s exponent field is `< H`. -/
theorem top_conj_iff {P E H : Nat} (hE : 2 ≤ E) (hH : H = 2 ^ (E - 1)) {σ : Nat → Nat → Bool}
    {a b c : Term} {wU : Flt} {ch : Nat} (hwU : wU.e < 2 ^ E) (hch1 : H ≤ ch) (hch2 : ch < 2 ^ E)
    (ha : Rep P E σ a wU) (hb : Rep P E σ b ⟨false, ch, 0⟩) (hc : Rep P E σ c ⟨false, H - 1, 0⟩) :
    (Fml.eq (.and a (.and b (.not c))) (.const 0)).holdsMSB (1 + E + P) σ ↔ wU.e < H := by
  have hEH : 2 ^ E = 2 * H := by rw [hH]; exact two_pow_E hE
  have top : ∀ x : Nat, H ≤ x → x < 2 ^ E → x.testBit (E - 1) = true := by
    intro x h1 h2
    have hx : x = 2 ^ (E - 1) + (x - H) := by omega
    rw [hx, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
    rfl
  have low : ∀ j, (H - 1).testBit j = decide (j < E - 1) := by
    intro j; rw [hH, Nat.testBit_two_pow_sub_one]
  simp only [Fml.holdsMSB, Term.evMSB, Nat.zero_testBit]
  constructor
  · intro h
    have h' := h E (by omega)
    rw [ha E (by omega), hb E (by omega), hc E (by omega)] at h'
    simp only [bit, show E ≠ 0 by omega, Nat.le_refl, ↓reduceIte, top ch hch1 hch2, low,
      Nat.lt_irrefl, decide_false, Bool.not_false, Bool.and_true] at h'
    exact Nat.lt_of_not_le fun hge => by rw [top wU.e hge hwU] at h'; exact absurd h' (by decide)
  · intro hl i hi
    rw [ha i hi, hb i hi, hc i hi]
    unfold bit
    by_cases h0 : i = 0
    · simp [h0]
    by_cases h1 : i ≤ E
    · simp only [h0, h1, ↓reduceIte, low]
      by_cases hiE : i - 1 < E - 1
      · simp [hiE]
      · rw [show i - 1 = E - 1 by omega, Nat.testBit_lt_two_pow (by omega : wU.e < 2 ^ (E - 1))]
        simp
    · simp only [h0, h1, ↓reduceIte, Nat.zero_testBit]
      split <;> simp

/-! ### `pinsU_iff` and `mainU` with the top-bit fact in place of `hU1` -/

section UextTop
variable {P E H : Nat} (hu : UP P E H) (enc : UnsignedExtEnc E)
include hu

variable (R : SignedArith P E) (T M d : Nat) (ord : Nat → List Nat) (xs : Nat → FZS)

/-- `pinsU_iff` with `U`'s exponent code `< H` assumed instead of `hU1`: the pins and the
`U` gadget hold iff `J = 2`,
`X_i = 2^(ex i + 1)`, `U = 2 (2 - 2^{-p₀})`, and the free inputs are `2 (1 + k/2^P)` with
`2^q ∣ k`. -/
theorem pinsU_iff_top
    (hTop : (wF enc.toExpEnc (reluS (xs (7 + 3 * T + M)))).e < H)
    {p0 q : Nat} (ex : Nat → Nat) (hd2 : 2 ≤ d)
    (hord : ∀ v, (ord v).Perm (List.range d)) (hdU : 7 + 3 * T + M < d)
    (hwf : ∀ v, v < d → (xs v).wf P E) (hPq : P = p0 + q) (hp0 : 2 ≤ p0)
    (hM4 : 4 ≤ M) (hex : ∀ i, i < M → 1 ≤ ex i ∧ ex i ≤ p0) (hex3 : ex 3 = p0)
    (hYk : ∀ j, j < E - 1 → outU R ord xs T M (oYk T M j) = chartF E 0 ⟨false, 2 ^ j, 0⟩) :
    (pinFml T M E ex).holdsMSB (1 + E + P)
        (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) ↔
      xs 0 = chartF E 0 ⟨false, 1, 0⟩ ∧
      (∀ i, i < M → xs (7 + 3 * T + i) = chartF E 0 ⟨false, ex i + 1, 0⟩) ∧
      xs (7 + 3 * T + M) = chartF E 0 ⟨false, 1, 2 ^ P - 2 ^ (q + 1)⟩ ∧
      (∀ u, u < 6 + 3 * T → ∃ k, xs (u + 1) = chartF E 0 ⟨false, 1, k⟩ ∧ k % 2 ^ q = 0) := by
  obtain ⟨c0, c1, -, -⟩ := constsU hu R T M d ord xs hd2 hord hwf
  have hE2 := hu.E2; have hh := hu.hH; have hpp := hu.hP; have hEH := hu.HE
  have hHg := hu.H_ge
  have hqP : 2 ^ q ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
  have hq1 : 2 ^ (q + 1) ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
  have hq2 : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ]; omega
  have hP1 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hq0 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hP4 : 4 ≤ 2 ^ P := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ P by omega); simpa using this
  have rw0 : ∀ v (w : Flt), outU R ord xs T M v = chartF E 0 w → w.e < H →
      Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) (.var v) w :=
    fun v w h he => rep_varF _ _ v (by rw [h, wF_c0 hu enc _ he])
  have hrexp : ∀ v, v < H → Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i)
      (expT T M v (E - 1)) ⟨false, v, 0⟩ := by
    intro v hv
    have h := rep_expTG T M v (E - 1) (fun j hj => rw0 _ _ (hYk j hj) (by
      show 2 ^ j < H; rw [hh]; exact Nat.pow_lt_pow_right (by decide) hj)) (E - 1) (Nat.le_refl _)
    rwa [Nat.mod_eq_of_lt (by rw [← hh]; exact hv)] at h
  have rv : ∀ v, v < 7 + 3 * T + M →
      Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i)
        (.var v) (wF enc.toExpEnc (reluS (xs v))) := by
    intro v hv
    have := rep_var (P := P) enc.toExpEnc (outU R ord xs T M) v
    rwa [outU_copyL hu R T M d ord xs hd2 hord hwf v hv (by omega)] at this
  have r4 : Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i)
      (.var (nL T M + 4)) (wF enc.toExpEnc (reluS (xs (7 + 3 * T + M)))) := by
    have := rep_var (P := P) enc.toExpEnc (outU R ord xs T M) (nL T M + 4)
    rwa [outU_nL R ord xs T M 4 (by omega),
      show [NeuronG.constB 2, .constB 4, .constB 3, .constB 5, .copy (7 + 3 * T + M),
        .addB (7 + 3 * T + M) 4].getD 4 (.constB 0) = .copy (7 + 3 * T + M) from rfl,
      gS_copy R hE2 (hord _) hd2 xs hwf _ hdU] at this
  have rN0 := rw0 _ _ c0 (by show 1 < H; omega)
  have rN1 := rw0 _ _ c1 (by show 2 < H; omega)
  have rz : Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) (.const 0)
      ⟨false, 0, 0⟩ := rep_const (Nat.two_pow_pos P)
  have r1 : Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) (.const 1)
      ⟨false, 0, 1⟩ := rep_const (by omega)
  have w10 : Flt.wf P E ⟨false, 1, 0⟩ := fwf (by omega) (Nat.two_pow_pos P)
  have w00 : Flt.wf P E ⟨false, 0, 0⟩ := fwf (by omega) (Nat.two_pow_pos P)
  have hne : ∀ e k : Nat, e ≠ 0 → (⟨false, e, k⟩ : Flt) ≠ ⟨false, 0, 0⟩ :=
    fun e k h h' => h (congrArg Flt.e h')
  -- `J` and the `X` pins
  have A1 := pinU_relu hu enc (hwf 0 (by omega)) w10 rfl (by show 1 < H; omega)
    (hne 1 0 (by omega)) (rv 0 (by omega)) rN0
  have A2 : (∀ i, i < M → (Fml.eq (.var (7 + 3 * T + i)) (expT T M (ex i + 1) (E - 1))).holdsMSB
      (1 + E + P) (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i)) ↔
      ∀ i, i < M → xs (7 + 3 * T + i) = chartF E 0 ⟨false, ex i + 1, 0⟩ :=
    forall_congr' fun i => imp_congr_right fun hi => by
      have := hex i hi
      exact pinU_relu hu enc (hwf _ (by omega)) (fwf (by omega) (Nat.two_pow_pos P)) rfl
        (by show ex i + 1 < H; omega) (hne _ 0 (by omega)) (rv _ (by omega))
        (hrexp _ (by omega))
  -- the `U` gadget, given its value
  have UV : ∀ k, xs (7 + 3 * T + M) = chartF E 0 ⟨false, 1, k⟩ → k < 2 ^ P → k % 2 = 0 →
      xs 0 = chartF E 0 ⟨false, 1, 0⟩ →
      (∀ i, i < M → xs (7 + 3 * T + i) = chartF E 0 ⟨false, ex i + 1, 0⟩) →
      ((Fml.eq (Term.xor (.var (nL T M + 4)) (.var (nL T M + 5)))
        (.or (Term.xor (.var (7 + 3 * T + M + 3)) (.var (7 + 3 * T + 3)))
          (.or (.var (nL T M)) (.var (nL T M + 1))))).holdsMSB (1 + E + P)
        (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) ↔
        k = 2 ^ P - 2 ^ (q + 1)) := by
    intro k hU hk hk2 hJ hX
    have r4' : Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i)
        (.var (nL T M + 4)) ⟨false, 1, k⟩ := by
      rw [hU, chart_relu rfl, wF_c0 hu enc _ (by show 1 < H; omega)] at r4; exact r4
    have r5 := rw0 _ _ (outU_ush hu R T M d ord xs hd2 hord hwf hdU k hU hk hk2)
      (by show 2 < H; omega)
    have hX3 := hX 3 (by omega)
    rw [hex3] at hX3
    have rm := rw0 _ _ (outU_mark hu R T M d ord xs 3 p0 hd2 hord hwf (by omega) (by omega) hJ
      hX3 (by omega) (by omega)) (by show p0 + 1 < H; omega)
    have rx : Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i)
        (.var (7 + 3 * T + 3)) ⟨false, p0 + 1, 0⟩ := by
      have := rv (7 + 3 * T + 3) (by omega)
      rwa [hX3, chart_relu rfl, wF_c0 hu enc _ (by show p0 + 1 < H; omega)] at this
    rw [eq_rep (rep_xor r4' r5) (rep_or (rep_xor rm rx) (rep_or rN0 rN1))
      (fX_wf (fwf (by omega) hk) (fwf (by omega) (by omega)))
      (fO_wf (fX_wf (fwf (by omega) (Nat.pow_lt_pow_right (by decide) (by omega)))
        (fwf (by omega) (Nat.two_pow_pos P))) (fO_wf w10 (fwf (by omega) (Nat.two_pow_pos P))))]
    simp only [fX, fO, Flt.mk.injEq, Nat.xor_self, Nat.xor_zero, Nat.or_zero,
      Bool.xor_self, Bool.or_self, true_and]
    rw [show P - p0 = q by omega]
    constructor
    · rintro ⟨-, h⟩; exact u_bits hk (by omega) h
    · rintro rfl; exact ⟨by decide, u_bits_rev (by omega)⟩
  simp only [pinFml, holdsMSB_conj, holdsMSB_allRange]
  rw [A1, A2]
  have rL := hrexp (2 ^ (E - 1) - 1) (by omega)
  have hU3 : ∀ x : Flt, x.wf P E → wF enc.toExpEnc (reluS (xs (7 + 3 * T + M))) = x →
      ((Fml.eq (.and (.var (nL T M + 4)) (expT T M (2 ^ (E - 1) - 1) (E - 1)))
        (.var (nL T M))).holdsMSB (1 + E + P)
          (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) ↔
        x.e % 2 ^ (E - 1) = 1) ∧
      ((Fml.eq (.and (.var (nL T M + 4)) (.const 1)) (.const 0)).holdsMSB (1 + E + P)
          (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) ↔
        x.k % 2 = 0) := by
    intro x hxw hx
    rw [hx] at r4
    rw [eq_rep (rep_and r4 rL) rN0 (fA_wf (fwf (by omega) (Nat.two_pow_pos P))) w10,
      eq_rep (rep_and r4 r1) rz (fA_wf (fwf (by omega) (by omega))) w00]
    simp only [fA, Flt.mk.injEq, Bool.and_false, Nat.and_zero, true_and, and_true,
      Nat.and_two_pow_sub_one_eq_mod]
    have := Nat.and_two_pow_sub_one_eq_mod x.k 1
    simp only [Nat.pow_one, show 2 - 1 = 1 from rfl] at this
    rw [this]
  have hfree : ∀ x : Flt, x.wf P E → ∀ u, u < 6 + 3 * T →
      wF enc.toExpEnc (reluS (xs (u + 1))) = x →
      outU R ord xs T M (nL T M + 5) = chartF E 0 ⟨false, 2, 2 ^ P - 2 ^ q⟩ →
      ((Fml.eq (.and (.var (u + 1)) (Lt T M)) (.var (nL T M))).holdsMSB (1 + E + P)
          (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) ↔
        x.s = false ∧ x.e = 1 ∧ x.k % 2 ^ q = 0) := by
    intro x hxw u hu hx h5
    have ru := rv (u + 1) (by omega)
    rw [hx] at ru
    have rLt : Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i)
        (Lt T M) ⟨true, 2 ^ E - 1, 2 ^ q - 1⟩ := by
      have h := rep_xor (rw0 _ _ h5 (by show 2 < H; omega)) rN1
      have e : fX ⟨false, 2, 2 ^ P - 2 ^ q⟩ ⟨false, 2, 0⟩ = ⟨false, 0, 2 ^ P - 2 ^ q⟩ := by
        simp [fX]
      rw [e] at h
      unfold Lt
      exact rep_not_mant (by omega) h
    rw [eq_rep (rep_and ru rLt) rN0 (fA_wf (fwf (by omega) (by omega))) w10]
    simp only [fA, Flt.mk.injEq, Bool.and_true, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hxw.1]
  have hUsh : xs (7 + 3 * T + M) = chartF E 0 ⟨false, 1, 2 ^ P - 2 ^ (q + 1)⟩ →
      outU R ord xs T M (nL T M + 5) = chartF E 0 ⟨false, 2, 2 ^ P - 2 ^ q⟩ := by
    intro hU
    rw [outU_ush hu R T M d ord xs hd2 hord hwf hdU _ hU (by omega) (by omega)]
    congr 2; omega
  constructor
  · rintro ⟨hJ, hX, h3, h4, h5, h6⟩
    have hxw : (wF enc.toExpEnc (reluS (xs (7 + 3 * T + M)))).wf P E :=
      wF_wf _ (reluS_wf (hwf _ hdU))
    obtain ⟨e3, e4⟩ := hU3 _ hxw rfl
    have he : (wF enc.toExpEnc (reluS (xs (7 + 3 * T + M)))).e = 1 := by
      have h := e3.mp h3
      rwa [Nat.mod_eq_of_lt (by rw [← hh]; exact hTop)] at h
    have hk2 := e4.mp h4
    generalize hx : wF enc.toExpEnc (reluS (xs (7 + 3 * T + M))) = x at he hk2 hxw
    obtain ⟨hUf, hus⟩ := relu_invU hu enc (hwf _ hdU) hx (by rw [he]; omega)
      (fun h => by rw [h] at he; simp at he)
    have hUf' : xs (7 + 3 * T + M) = chartF E 0 ⟨false, 1, x.k⟩ := by
      rw [hUf]; cases x; simp only at hus he ⊢; rw [hus, he]
    have hk := (UV _ hUf' hxw.2 hk2 hJ hX).mp h5
    rw [hk] at hUf'
    refine ⟨hJ, hX, hUf', fun u huT => ?_⟩
    have hxw' : (wF enc.toExpEnc (reluS (xs (u + 1)))).wf P E :=
      wF_wf _ (reluS_wf (hwf _ (by omega)))
    obtain ⟨hs, he1, hkq⟩ := (hfree _ hxw' u huT rfl (hUsh hUf')).mp (h6 u huT)
    generalize hy : wF enc.toExpEnc (reluS (xs (u + 1))) = y at hs he1 hkq
    obtain ⟨hf, -⟩ := relu_invU hu enc (hwf _ (by omega)) hy (by rw [he1]; omega)
      (fun h => by rw [h] at he1; simp at he1)
    refine ⟨y.k, ?_, hkq⟩
    rw [hf]; cases y; simp only at hs he1 ⊢; rw [hs, he1]
  · rintro ⟨hJ, hX, hU, hF⟩
    have hxU : wF enc.toExpEnc (reluS (xs (7 + 3 * T + M))) =
        ⟨false, 1, 2 ^ P - 2 ^ (q + 1)⟩ := by
      rw [hU, chart_relu rfl, wF_c0 hu enc _ (by show 1 < H; omega)]
    obtain ⟨e3, e4⟩ := hU3 _ (fwf (by omega) (by omega)) hxU
    refine ⟨hJ, hX, e3.mpr (show 1 % 2 ^ (E - 1) = 1 from Nat.mod_eq_of_lt (by omega)),
      e4.mpr (show (2 ^ P - 2 ^ (q + 1)) % 2 = 0 by omega),
      (UV _ hU (by omega) (by omega) hJ hX).mpr rfl, fun u huT => ?_⟩
    obtain ⟨k, hk, hkq⟩ := hF u huT
    have hkw := hwf (u + 1) (by omega)
    rw [hk] at hkw
    exact (hfree ⟨false, 1, k⟩ (fwf (by omega) hkw.2.2) u huT
      (by rw [hk, chart_relu rfl, wF_c0 hu enc _ (by show 1 < H; omega)]) (hUsh hU)).mpr
      ⟨rfl, rfl, hkq⟩

end UextTop

/-- `mainU` with the top-bit fact on `U` in place of `hU1`. Assembly for unsigned-extended
encodings: basis gadget, pins, and the `Lt`-masked tiling
formula, over signed inputs. -/
theorem mainU_top {P E H K W N p0 δ T M d : Nat} {Ht Vt : Nat → Nat → Bool} {init : List Nat}
    {ex : Nat → Nat} (hu : UP P E H) (enc : UnsignedExtEnc E)
    (R : SignedArith P E) (ord : Nat → List Nat)
    (hord : ∀ v, (ord v).Perm (List.range d)) (hPδ : P = p0 + δ)
    (hW : 1 ≤ W) (hN : N = W * W) (hp0 : p0 = N + W) (hKE : E = K + 3)
    (hKP : 2 * 2 ^ K ≤ P)
    (hd : d = 7 + 3 * T + M + 1 + 2 * K) (hM : M = init.length + 4) (hm : init.length ≤ W)
    (hT : ∀ t ∈ init, t < T)
    (hex0 : ex 0 = 1) (hex1 : ex 1 = W) (hex2 : ex 2 = N) (hex3 : ex 3 = p0)
    (hexc : ∀ c, ex (4 + c) = c + 1) :
    (∃ xs : Nat → FZS, (∀ v, v < d → (xs v).wf P E) ∧
      (Fml.conj (allRange K (stepFml T M)) (Fml.conj (pinFml T M E ex)
        (Fml.trL (Lt T M) (phi2F T E (7 + 3 * T + M) (7 + 3 * T + M + M) Ht Vt init)))).holdsMSB
        (1 + E + P) (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) ∧
        (wF enc.toExpEnc (reluS (xs (7 + 3 * T + M)))).e < H)
      ↔ SolvW W T Ht Vt init := by
  subst hPδ
  have hNW : W ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left W hW
  have hexr := hexr_of (M := M) hW hN hp0 hex0 hex1 hex2 hex3 hexc (by omega)
  have hE2 := hu.E2; have hh := hu.hH; have hpp := hu.hP; have hEH := hu.HE
  have hHg := hu.H_ge; have hsh := hu.shift
  have hpE : p0 < 2 ^ E := by omega
  have hd2 : 2 ≤ d := by omega
  have hdel : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
  have hd1 : 2 ^ (δ + 1) = 2 * 2 ^ δ := by rw [Nat.pow_succ]; omega
  have hPd : 2 ^ (δ + 1) ≤ 2 ^ (p0 + δ) := Nat.pow_le_pow_right (by decide) (by omega)
  have hP1 : 2 ^ (p0 + δ) = 2 * 2 ^ (p0 + δ - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hcode0 : ∀ a, 0 + 1 ≤ a → a ≤ 0 + p0 + 1 →
      enc.code ((a : Int) - ((0 : Nat) : Int)) = a := by
    intro a h1 h2
    rw [show (a : Int) - ((0 : Nat) : Int) = ((a : Nat) : Int) by omega]
    exact enc.nonneg_eq a (by omega)
  -- the tiling part, for any `xs` whose `U` is pinned
  have tiling : ∀ xs : Nat → FZS, (∀ v, v < d → (xs v).wf (p0 + δ) E) →
      xs (7 + 3 * T + M) = chartF E 0 ⟨false, 1, 2 ^ (p0 + δ) - 2 ^ (δ + 1)⟩ →
      ∀ ys : Nat → Flt, (∀ v, v < 7 + 3 * T + M → xs v = chartF E 0 (liftF 0 δ (ys v))) →
      (∀ v, v < 7 + 3 * T + M → (ys v).wf p0 E) → ys 0 = ⟨false, 0, 0⟩ →
      (∀ u, u < 6 + 3 * T → (ys (u + 1)).s = false ∧ (ys (u + 1)).e = 0) →
      (∀ i, i < M → ys (7 + 3 * T + i) = ⟨false, ex i, 0⟩) →
      ((Fml.trL (Lt T M) (phi2F T E (7 + 3 * T + M) (7 + 3 * T + M + M) Ht Vt init)).holdsMSB
        (1 + E + (p0 + δ)) (fun v i => (outU R ord xs T M v).word (p0 + δ) E enc.toExpEnc i) ↔
        GoodP p0 W N T Ht Vt init (fun v j => mb p0 (ys v) j)) := by
    intro xs hwf hU ys hxs hwfy hJ hfree hX
    obtain ⟨-, c1, -, -⟩ := constsU hu R T M d ord xs hd2 hord hwf
    have hUsh : outU R ord xs T M (nL T M + 5) =
        chartF E 0 ⟨false, 2, 2 ^ (p0 + δ) - 2 ^ δ⟩ := by
      rw [outU_ush hu R T M d ord xs hd2 hord hwf (by omega) _ hU (by omega) (by omega)]
      congr 2; omega
    have rw0 : ∀ v (w : Flt), outU R ord xs T M v = chartF E 0 w → w.e < H →
        Rep (p0 + δ) E (fun v i => (outU R ord xs T M v).word (p0 + δ) E enc.toExpEnc i)
          (.var v) w :=
      fun v w h he => rep_varF _ _ v (by rw [h, wF_c0 hu enc _ he])
    have hLt : Rep (p0 + δ) E
        (fun v i => (outU R ord xs T M v).word (p0 + δ) E enc.toExpEnc i)
        (Lt T M) ⟨true, 2 ^ E - 1, 2 ^ δ - 1⟩ := by
      have h := rep_xor (rw0 _ _ hUsh (by show 2 < H; omega)) (rw0 _ _ c1 (by show 2 < H; omega))
      have e : fX ⟨false, 2, 2 ^ (p0 + δ) - 2 ^ δ⟩ ⟨false, 2, 0⟩ =
          ⟨false, 0, 2 ^ (p0 + δ) - 2 ^ δ⟩ := by simp [fX]
      rw [e] at h; unfold Lt; exact rep_not_mant (by omega) h
    exact tilingS (o := 0) (h := 0) enc.toExpEnc hE2 R ord hord (by omega) hW hN hp0 hpE hM hm
      hT hex0 hex1 hex2 hex3 hexc (by omega) (by omega) hcode0 xs hwf _
      (fun v hv => outU_lt R ord xs T M v (by unfold nL; omega)) (Lt T M)
      (window_of_rep rfl hLt) ys hxs hwfy hJ hfree hX
  constructor
  · rintro ⟨xs, hwf, ⟨hb', hpin, htil⟩, hTop⟩
    obtain ⟨hbi, hbv⟩ := basisU_iff hu enc R T M d ord xs K hd2 hord (by omega) hwf hKP
    have hYk := hbv (fun s hs => ((hbi.mp hb') s hs).1)
    obtain ⟨hJ, hX, hU, hF⟩ := (pinsU_iff_top hu enc R T M d ord xs hTop (q := δ) ex hd2 hord
      (by omega) hwf rfl (by omega) (by omega) hexr hex3 (fun j hj => hYk j (by omega))).mp hpin
    let ys : Nat → Flt := fun v => trc δ (lowr 1 (wF enc.toExpEnc (xs v)))
    have hys : ∀ v (w : Flt), w.e < H → xs v = chartF E 0 w → ys v = trc δ (lowr 1 w) := by
      intro v w hw h
      show trc δ (lowr 1 (wF enc.toExpEnc (xs v))) = _
      rw [h, wF_c0 hu enc _ hw]
    have hxs : ∀ v, v < 7 + 3 * T + M → xs v = chartF E 0 (liftF 0 δ (ys v)) := by
      intro v hv
      by_cases h0 : v = 0
      · subst h0
        rw [hys 0 _ (by show 1 < H; omega) hJ,
          lift_trc 0 δ _ (by show 0 + 1 ≤ 1; omega) (Nat.zero_mod _), hJ]
      by_cases h1 : v < 7 + 3 * T
      · obtain ⟨k, hk, hkq⟩ := hF (v - 1) (by omega)
        rw [show v - 1 + 1 = v by omega] at hk
        rw [hys v _ (by show 1 < H; omega) hk, lift_trc 0 δ _ (by show 0 + 1 ≤ 1; omega) hkq, hk]
      · have := hX (v - (7 + 3 * T)) (by omega)
        rw [show 7 + 3 * T + (v - (7 + 3 * T)) = v by omega] at this
        have hev := hexr (v - (7 + 3 * T)) (by omega)
        rw [hys v _ (by show ex (v - (7 + 3 * T)) + 1 < H; omega) this,
          lift_trc 0 δ _ (by show 0 + 1 ≤ ex (v - (7 + 3 * T)) + 1; omega) (Nat.zero_mod _), this]
    have hwfy : ∀ v, v < 7 + 3 * T + M → (ys v).wf p0 E := by
      intro v hv
      have h := hwf v (by omega)
      rw [hxs v hv] at h
      unfold chartF at h
      rw [flt_wf_iff hE2] at h
      obtain ⟨-, h2, h3⟩ := h
      simp only [liftF] at h2 h3
      refine ⟨by omega, ?_⟩
      rw [Nat.pow_add] at h3
      exact Nat.lt_of_mul_lt_mul_right h3
    have hJy : ys 0 = ⟨false, 0, 0⟩ := by
      rw [hys 0 _ (by show 1 < H; omega) hJ]
      show (⟨false, 1 - 1, 0 / 2 ^ δ⟩ : Flt) = _
      rw [Nat.sub_self, Nat.zero_div]
    have hfreey : ∀ u, u < 6 + 3 * T → (ys (u + 1)).s = false ∧ (ys (u + 1)).e = 0 := by
      intro u hu
      obtain ⟨k, hk, _⟩ := hF u hu
      rw [hys _ _ (by show 1 < H; omega) hk]
      exact ⟨rfl, Nat.sub_self _⟩
    have hXy : ∀ i, i < M → ys (7 + 3 * T + i) = ⟨false, ex i, 0⟩ := by
      intro i hi
      have := hexr i hi
      rw [hys _ _ (by show ex i + 1 < H; omega) (hX i hi)]
      show (⟨false, ex i + 1 - 1, 0 / 2 ^ δ⟩ : Flt) = _
      rw [Nat.zero_div, Nat.add_sub_cancel]
    exact good_solvable hW hN hp0 hm hT
      ((tiling xs hwf hU ys hxs hwfy hJy hfreey hXy).mp htil)
  · rintro ⟨τ, hτ, hinit, hH, hV⟩
    let ys : Nat → Flt := fun v =>
      ⟨false, if 7 + 3 * T ≤ v then ex (v - (7 + 3 * T)) else 0, kOf p0 (Pw p0 W N T τ v)⟩
    have hk0 : ∀ v, (v = 0 ∨ 7 + 3 * T ≤ v) → kOf p0 (Pw p0 W N T τ v) = 0 := by
      intro v hv
      unfold kOf
      apply natOfBits_false
      intro i
      simp [Pw, P0_out hv]
    have hle : ∀ v, v < 7 + 3 * T + M → (ys v).e ≤ p0 := by
      intro v hv
      show (if 7 + 3 * T ≤ v then ex (v - (7 + 3 * T)) else 0) ≤ p0
      split
      · exact (hexr _ (by omega)).2
      · exact Nat.zero_le _
    have hwfy : ∀ v, v < 7 + 3 * T + M → (ys v).wf p0 E := fun v hv =>
      ⟨by have := hle v hv; omega, kOf_lt p0 _⟩
    have hJ : ys 0 = ⟨false, 0, 0⟩ := by
      show (⟨false, if 7 + 3 * T ≤ 0 then ex (0 - (7 + 3 * T)) else 0,
        kOf p0 (Pw p0 W N T τ 0)⟩ : Flt) = ⟨false, 0, 0⟩
      rw [hk0 0 (Or.inl rfl), ifN (by omega)]
    have hfree : ∀ u, u < 6 + 3 * T → (ys (u + 1)).s = false ∧ (ys (u + 1)).e = 0 := by
      intro u _
      refine ⟨rfl, ?_⟩
      show (if 7 + 3 * T ≤ u + 1 then ex (u + 1 - (7 + 3 * T)) else 0) = 0
      rw [ifN (by omega)]
    have hX : ∀ i, i < M → ys (7 + 3 * T + i) = ⟨false, ex i, 0⟩ := by
      intro i _
      show (⟨false, if 7 + 3 * T ≤ 7 + 3 * T + i then ex (7 + 3 * T + i - (7 + 3 * T)) else 0,
        kOf p0 (Pw p0 W N T τ (7 + 3 * T + i))⟩ : Flt) = ⟨false, ex i, 0⟩
      rw [hk0 _ (Or.inr (by omega)), ifP (by omega), show 7 + 3 * T + i - (7 + 3 * T) = i by omega]
    have hF : (fun v j => mb p0 (ys v) j) = Pw p0 W N T τ := by
      funext v j
      show mb p0 ⟨false, _, kOf p0 (Pw p0 W N T τ v)⟩ j = Pw p0 W N T τ v j
      rw [mb_kOf]
      unfold Pw
      cases decide (1 ≤ j ∧ j ≤ p0) <;> rfl
    let xs : Nat → FZS := fun v =>
      if v < 7 + 3 * T + M then chartF E 0 (liftF 0 δ (ys v))
      else if v = 7 + 3 * T + M then chartF E 0 ⟨false, 1, 2 ^ (p0 + δ) - 2 ^ (δ + 1)⟩
      else if (v - (7 + 3 * T + M) - 1) % 2 = 0 then
        chartF E 0 ⟨false, 2 * 2 ^ ((v - (7 + 3 * T + M) - 1) / 2 + 1), 0⟩
      else chartF E 0 ⟨false, 0, 2 ^ (p0 + δ - 2 ^ ((v - (7 + 3 * T + M) - 1) / 2 + 1))⟩
    have hxlo : ∀ v, v < 7 + 3 * T + M → xs v = chartF E 0 (liftF 0 δ (ys v)) :=
      fun v hv => ifP hv
    have hxU : xs (7 + 3 * T + M) = chartF E 0 ⟨false, 1, 2 ^ (p0 + δ) - 2 ^ (δ + 1)⟩ := by
      show (if _ then _ else _) = _
      rw [ifN (by omega), ifP rfl]
    have hxY : ∀ s, xs (iY T M s) = chartF E 0 ⟨false, 2 * 2 ^ (s + 1), 0⟩ := by
      intro s
      show (if _ then _ else _) = _
      unfold iY
      rw [ifN (by omega), ifN (by omega), ifP (by omega),
        show (7 + 3 * T + M + 1 + 2 * s - (7 + 3 * T + M) - 1) / 2 = s by omega]
    have hxZ : ∀ s, xs (iZ T M s) = chartF E 0 ⟨false, 0, 2 ^ (p0 + δ - 2 ^ (s + 1))⟩ := by
      intro s
      show (if _ then _ else _) = _
      unfold iZ
      rw [ifN (by omega), ifN (by omega), ifN (by omega),
        show (7 + 3 * T + M + 2 + 2 * s - (7 + 3 * T + M) - 1) / 2 = s by omega]
    have hwfx : ∀ v, v < d → (xs v).wf (p0 + δ) E := by
      intro v hv
      by_cases h1 : v < 7 + 3 * T + M
      · rw [hxlo v h1]
        have hl := hle v h1
        have e : liftF 0 δ (ys v) = ⟨false, (ys v).e + (0 + 1), (ys v).k * 2 ^ δ⟩ := rfl
        rw [e]
        exact (hu.ch rfl (by omega) (by
          rw [Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_right (kOf_lt _ _) (Nat.two_pow_pos δ))).wf hE2
      by_cases h2 : v = 7 + 3 * T + M
      · subst h2; rw [hxU]
        exact (hu.ch rfl (by omega) (by omega)).wf hE2
      have hs : (v - (7 + 3 * T + M) - 1) / 2 < K := by omega
      have hpow : 2 ^ ((v - (7 + 3 * T + M) - 1) / 2 + 1) ≤ 2 ^ K :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpos := Nat.two_pow_pos ((v - (7 + 3 * T + M) - 1) / 2 + 1)
      by_cases h3 : (v - (7 + 3 * T + M) - 1) % 2 = 0
      · rw [show v = iY T M ((v - (7 + 3 * T + M) - 1) / 2) by unfold iY; omega, hxY]
        exact (hu.ch rfl (by omega) (Nat.two_pow_pos _)).wf hE2
      · rw [show v = iZ T M ((v - (7 + 3 * T + M) - 1) / 2) by unfold iZ; omega, hxZ]
        exact (hu.ch rfl (by omega) (Nat.pow_lt_pow_right (by decide) (by omega))).wf hE2
    obtain ⟨hbi, hbv⟩ := basisU_iff hu enc R T M d ord xs K hd2 hord (by omega) hwfx hKP
    have hYk := hbv (fun s _ => hxY s)
    have hJx : xs 0 = chartF E 0 ⟨false, 1, 0⟩ := by
      rw [hxlo 0 (by omega), hJ]
      show chartF E 0 ⟨false, 0 + (0 + 1), 0 * 2 ^ δ⟩ = _
      simp only [Nat.zero_add, Nat.zero_mul]
    have hXx : ∀ i, i < M → xs (7 + 3 * T + i) = chartF E 0 ⟨false, ex i + 1, 0⟩ := by
      intro i hi; rw [hxlo _ (by omega), hX i hi]
      show chartF E 0 ⟨false, ex i + (0 + 1), 0 * 2 ^ δ⟩ = _
      simp only [Nat.zero_add, Nat.zero_mul]
    have hFx : ∀ u, u < 6 + 3 * T →
        ∃ k, xs (u + 1) = chartF E 0 ⟨false, 1, k⟩ ∧ k % 2 ^ δ = 0 := by
      intro u hu
      refine ⟨(ys (u + 1)).k * 2 ^ δ, ?_, Nat.mul_mod_left _ _⟩
      rw [hxlo _ (by omega)]
      obtain ⟨hs, he⟩ := hfree u hu
      show chartF E 0 ⟨(ys (u + 1)).s, (ys (u + 1)).e + (0 + 1), (ys (u + 1)).k * 2 ^ δ⟩ = _
      simp only [hs, he, Nat.zero_add]
    have hTop : (wF enc.toExpEnc (reluS (xs (7 + 3 * T + M)))).e < H := by
      rw [hxU, chart_relu rfl, wF_c0 hu enc _ (by show 1 < H; omega)]; show 1 < H; omega
    refine ⟨xs, hwfx, ⟨hbi.mpr (fun s _ => ⟨hxY s, hxZ s⟩),
      (pinsU_iff_top hu enc R T M d ord xs hTop (q := δ) ex hd2 hord (by omega) hwfx rfl (by omega)
        (by omega) hexr hex3 (fun j hj => hYk j (by omega))).mpr ⟨hJx, hXx, hxU, hFx⟩, ?_⟩, hTop⟩
    apply (tiling xs hwfx hxU ys hxlo hwfy hJ hfree hX).mpr
    rw [hF]
    exact complete_good hW hN hp0 hm hτ hinit hH hV

/-- The new conjunct of `reduceMSBUext` holds iff `U`'s exponent code is `< 2^(E-1)`, given the
basis gadget (which pins the `Y_k` read by `expT`) and the `1/2` neuron at index `vh`. -/
theorem extraU_iff {P E H K T M d vh : Nat} (hu : UP P E H) (enc : UnsignedExtEnc E)
    (R : SignedArith P E) (ord : Nat → List Nat) (hord : ∀ v, (ord v).Perm (List.range d))
    (xs : Nat → FZS) (hwf : ∀ v, v < d → (xs v).wf P E) (hKE : E = K + 3) (hKP : 2 * 2 ^ K ≤ P)
    (hd : d = 7 + 3 * T + M + 1 + 2 * K) (σ : Nat → Nat → Bool)
    (hσ : ∀ v, v < nL T M + 6 + 6 * K → ∀ i,
      σ v i = (outU R ord xs T M v).word P E enc.toExpEnc i)
    (hσh : ∀ i, σ vh i = bit P E ⟨false, enc.code (-1), 0⟩ i)
    (hstep : (allRange K (stepFml T M)).holdsMSB (1 + E + P)
      (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i)) :
    (Fml.eq (.and (.var (nL T M + 4)) (.and (.var vh) (.not (expT T M (2 ^ (E - 1) - 1) (E - 1)))))
      (.const 0)).holdsMSB (1 + E + P) σ ↔
      (wF enc.toExpEnc (reluS (xs (7 + 3 * T + M)))).e < H := by
  have hE2 := hu.E2; have hh := hu.hH; have hHg := hu.H_ge; have hEH := hu.HE
  have hd2 : 2 ≤ d := by omega
  obtain ⟨hbi, hbv⟩ := basisU_iff hu enc R T M d ord xs K hd2 hord (by omega) hwf hKP
  have hYk := hbv (fun s hs => ((hbi.mp hstep) s hs).1)
  have rv : ∀ v (w : Flt), v < nL T M + 6 + 6 * K → wF enc.toExpEnc (outU R ord xs T M v) = w →
      Rep P E σ (.var v) w := by
    intro v w hv h i _
    simp only [Term.evMSB]; rw [hσ v hv i, word_wF, h]
  have rY : ∀ j, j < E - 1 → Rep P E σ (.var (oYk T M j)) ⟨false, 2 ^ j, 0⟩ := fun j hj =>
    rv _ _ (oYk_lt T M K j (by omega)) (by
      rw [hYk j (by omega), wF_c0 hu enc _ (by
        show 2 ^ j < H; rw [hh]; exact Nat.pow_lt_pow_right (by decide) hj)])
  have rX := rep_expTG T M (2 ^ (E - 1) - 1) (E - 1) rY (E - 1) (Nat.le_refl _)
  rw [Nat.mod_eq_of_lt (by omega)] at rX
  have rU : Rep P E σ (.var (nL T M + 4)) (wF enc.toExpEnc (reluS (xs (7 + 3 * T + M)))) := by
    refine rv _ _ (by omega) ?_
    rw [outU_nL R ord xs T M 4 (by omega),
      show [NeuronG.constB 2, .constB 4, .constB 3, .constB 5, .copy (7 + 3 * T + M),
        .addB (7 + 3 * T + M) 4].getD 4 (.constB 0) = .copy (7 + 3 * T + M) from rfl,
      gS_copy R hE2 (hord _) hd2 xs hwf _ (by omega)]
  have rH : Rep P E σ (.var vh) ⟨false, enc.code (-1), 0⟩ := fun i _ => by
    simp only [Term.evMSB]; exact hσh i
  have hlo : -(2 ^ (E - 1) - 2 : Int) ≤ -1 := by rw [ipow2]; omega
  have hneg : H ≤ enc.code (-1) := by rw [hh]; exact enc.neg_ge (-1) hlo (by omega)
  have hlt : enc.code (-1) < 2 ^ E := enc.code_lt (-1) hlo (by rw [ipow2]; omega)
  have hwU : (wF enc.toExpEnc (reluS (xs (7 + 3 * T + M)))).e < 2 ^ E :=
    (wF_wf (p := P) _ (reluS_wf (hwf _ (by omega)))).1
  exact top_conj_iff hE2 hh hwU hneg hlt rU rH (by rw [hh]; exact rX)

/-! ### The reduction `reduceMSBUext` -/

abbrev Fml.trueF : Fml := QFnnReach.trueF

/-- `reduceMSB` plus the constant neuron `relu(1/2)` (index `(reduceMSB I).net.length`) and the
top-exponent-bit conjunct on `U` (word of neuron `nL T M + 4`). -/
def reduceMSBUext (I : TilingInst) : InstGH where
  p := (reduceMSB I).p
  E := (reduceMSB I).E
  d := (reduceMSB I).d
  net := (reduceMSB I).net.map NeuronGH.ofG ++ [.constHalf]
  phi1 := .trueF
  phi2 := .conj (reduceMSB I).phi2
    (.eq (.and (.var (nL I.T (I.init.length + 4) + 4))
      (.and (.var (reduceMSB I).net.length)
        (.not (expT I.T (I.init.length + 4) (2 ^ ((reduceMSB I).E - 1) - 1)
          ((reduceMSB I).E - 1)))))
      (.const 0))

theorem reduceMSB_net_length (I : TilingInst) :
    (reduceMSB I).net.length = nL I.T (I.init.length + 4) + 6 + 6 * (2 * I.n) := by
  simp [reduceMSB]

theorem extra_ok (I : TilingInst) :
    (Fml.eq (.and (.var (nL I.T (I.init.length + 4) + 4))
      (.and (.var (reduceMSB I).net.length)
        (.not (expT I.T (I.init.length + 4) (2 ^ ((reduceMSB I).E - 1) - 1)
          ((reduceMSB I).E - 1)))))
      (.const 0)).ok (nL I.T (I.init.length + 4) + 6 + 6 * (2 * I.n) + 1) 2 := by
  rw [reduceMSB_net_length]
  refine ⟨⟨by show _ < _; omega, by show _ < _; omega,
    expT_ok _ _ _ _ fun j' hj' => ?_⟩, Nat.two_pow_pos 2⟩
  have := oYk_lt I.T (I.init.length + 4) (2 * I.n) j' (by simp only [reduceMSB] at hj'; omega)
  omega

/-! ### Correctness -/

/-- **Theorem 4, unconditional.** MSB-first literals, signed §2 domain, **every**
unsigned-extended exponent encoding (two's complement, sign-magnitude, one's complement, ...),
every operand-level arithmetic rounding `1/2` exactly, every summation order. -/
theorem reduction_correct_msb_signed_uext_uncond (I : TilingInst) (hI : I.wf)
    (enc : UnsignedExtEnc (reduceMSBUext I).E)
    (R : SignedArithH (reduceMSBUext I).p (reduceMSBUext I).E)
    (ord : Nat → List Nat) (hord : ∀ v, (ord v).Perm (List.range (reduceMSBUext I).d)) :
    (reduceMSBUext I).SatSignedMSB enc.toExpEnc R ord ↔ I.Solvable := by
  have hN1 : 1 ≤ 4 ^ I.n := Nat.one_le_pow _ _ (by decide)
  have h22 : 2 ^ (2 * I.n + 2) = 4 * 4 ^ I.n := by
    rw [Nat.pow_add, Nat.pow_mul]; simp [Nat.mul_comm]
  have hK : 2 ^ (2 * I.n) = 4 ^ I.n := by rw [Nat.pow_mul]
  have hWN : 2 ^ I.n ≤ 4 ^ I.n := by
    rw [four_pow]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos I.n)
  have hu : UP (4 * 4 ^ I.n - 2) (2 * I.n + 3) (4 * 4 ^ I.n) :=
    ⟨by omega, by rw [show 2 * I.n + 3 - 1 = 2 * I.n + 2 by omega, h22], by omega⟩
  have key := mainU_top (P := 4 * 4 ^ I.n - 2) (E := 2 * I.n + 3) (H := 4 * 4 ^ I.n)
    (K := 2 * I.n) (W := 2 ^ I.n) (N := 4 ^ I.n) (p0 := 4 ^ I.n + 2 ^ I.n)
    (δ := 4 * 4 ^ I.n - 2 - (4 ^ I.n + 2 ^ I.n)) (T := I.T) (M := I.init.length + 4)
    (d := (reduceMSB I).d) (Ht := I.H) (Vt := I.V) (init := I.init) (ex := mkExp I.n)
    hu enc R.toSignedArith ord hord (by omega) Nat.one_le_two_pow (four_pow I.n) rfl rfl
    (by omega) rfl rfl hI.1 hI.2 (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp])
    (by simp [mkExp]) (mkExp_add4 I.n)
  refine Iff.trans ?_ key
  have hlen := reduceMSB_net_length I
  have hσ : ∀ (xs : Nat → FZS), ∀ v, v < nL I.T (I.init.length + 4) + 6 + 6 * (2 * I.n) → ∀ i,
      (paperNeuronGH R (ord v) ((reduceMSBUext I).net.getD v (.ofG (.constB 0))) xs).word
        (reduceMSBUext I).p (reduceMSBUext I).E enc.toExpEnc i =
      (outU R.toSignedArith ord xs I.T (I.init.length + 4) v).word (4 * 4 ^ I.n - 2)
        (2 * I.n + 3) enc.toExpEnc i := by
    intro xs v hv i
    have : (reduceMSBUext I).net.getD v (.ofG (.constB 0)) =
        .ofG (netG I.T (I.init.length + 4) v) := by
      show ((reduceMSB I).net.map NeuronGH.ofG ++ [NeuronGH.constHalf]).getD v _ = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp only [List.length_map]; omega),
        List.getElem?_map]
      show (Option.map NeuronGH.ofG (((List.range _).map _)[v]?)).getD _ = _
      rw [List.getElem?_map, List.getElem?_range hv]; rfl
    rw [this]; rfl
  have hσh : ∀ (xs : Nat → FZS), (∀ v, v < (reduceMSBUext I).d →
      (xs v).wf (reduceMSBUext I).p (reduceMSBUext I).E) → ∀ i,
      (paperNeuronGH R (ord (reduceMSB I).net.length)
        ((reduceMSBUext I).net.getD (reduceMSB I).net.length (.ofG (.constB 0))) xs).word
        (reduceMSBUext I).p (reduceMSBUext I).E enc.toExpEnc i =
      bit (4 * 4 ^ I.n - 2) (2 * I.n + 3) ⟨false, enc.code (-1), 0⟩ i := by
    intro xs hwf i
    have : (reduceMSBUext I).net.getD (reduceMSB I).net.length (.ofG (.constB 0)) =
        .constHalf := by
      show ((reduceMSB I).net.map NeuronGH.ofG ++ [NeuronGH.constHalf]).getD _ _ = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [List.length_map]; omega)]
      simp
    rw [this, constHalf_eval R (show 3 ≤ (reduceMSBUext I).E from hu.hE) (hord _) xs hwf]
    rfl
  constructor
  · rintro ⟨xs, hwf, -, h1, h2⟩
    have hM := (Fml.holdsMSB_congr (hσ xs) _ (phi2_okMSB I hI)).mp h1
    refine ⟨xs, hwf, hM, ?_⟩
    exact (extraU_iff (E := 2 * I.n + 3) (K := 2 * I.n) (T := I.T) (M := I.init.length + 4) hu enc
      R.toSignedArith ord hord xs hwf rfl (by omega) rfl _ (hσ xs) (hσh xs hwf) hM.1).mp h2
  · rintro ⟨xs, hwf, hM, hTop⟩
    refine ⟨xs, hwf, fun _ _ => rfl, (Fml.holdsMSB_congr (hσ xs) _ (phi2_okMSB I hI)).mpr hM, ?_⟩
    exact (extraU_iff (E := 2 * I.n + 3) (K := 2 * I.n) (T := I.T) (M := I.init.length + 4) hu enc
      R.toSignedArith ord hord xs hwf rfl (by omega) rfl _ (hσ xs) (hσh xs hwf) hM.1).mpr hTop

/-! ### Literals, precision, size -/

/-- Every BV literal of `reduceMSBUext I` is `0`, `1` or `3`. -/
theorem reduceMSBUext_consts (I : TilingInst) :
    (reduceMSBUext I).phi1.maxConst ≤ 3 ∧ (reduceMSBUext I).phi2.maxConst ≤ 3 := by
  refine ⟨by simp [reduceMSBUext, Fml.trueF, trueF, Fml.maxConst, Term.maxConst], ?_⟩
  apply Fml.maxConst_le
  intro c hc
  simp only [reduceMSBUext, Fml.consts, List.mem_append] at hc
  rcases hc with hc | hc
  · exact (reduceMSB_consts I).2 c hc
  · have := Fml.ok_consts _ (extra_ok I) c (List.mem_append.mpr hc)
    simp at this; omega

theorem reduceMSBUext_log2_p (I : TilingInst) : Nat.log2 (reduceMSBUext I).p ≤ 2 * I.n + 2 :=
  reduceMSB_log2_p I

/-- Polynomial size: `S = T + |init| + n + 1`. -/
theorem reduceMSBUext_size (I : TilingInst) (hI : I.wf) :
    (reduceMSBUext I).phi1.size + (reduceMSBUext I).phi2.size + (reduceMSBUext I).net.length ≤
      100000 * (I.T + I.init.length + I.n + 1) ^ 3 ∧
    (reduceMSBUext I).d ≤ 12 * (I.T + I.init.length + I.n + 1) := by
  refine ⟨?_, (reduceMSB_size I hI).2⟩
  have sX := Fml.size_le _ (extra_ok I)
  have nXe := expT_nodes I.T (I.init.length + 4) (2 ^ ((reduceMSB I).E - 1) - 1)
    ((reduceMSB I).E - 1)
  generalize hS : I.T + I.init.length + I.n + 1 = S
  have hS1 : 1 ≤ S := by omega
  have s2 := Fml.size_le _ (phi2_okMSB I hI)
  have n0 : ∀ s, (stepFml I.T (I.init.length + 4) s).nodes ≤ 80 := fun s => by
    simp [stepFml, Fml.nodes, Term.nodes, Term.xor]
  have n1 := allRange_nodes (2 * I.n) 80 _ (fun s _ => n0 s)
  have nX := allRange_nodes (I.init.length + 4) (3 * (2 * I.n + 3 - 1) + 3)
    (fun i => Fml.eq (.var (7 + 3 * I.T + i)) (expT I.T (I.init.length + 4) (mkExp I.n i + 1)
      (2 * I.n + 3 - 1))) (fun i _ => by
        have := expT_nodes I.T (I.init.length + 4) (mkExp I.n i + 1) (2 * I.n + 3 - 1)
        simp only [Fml.nodes, Term.nodes]; omega)
  have nF := allRange_nodes (6 + 3 * I.T) 14
    (fun u => Fml.eq (.and (.var (u + 1)) (Lt I.T (I.init.length + 4)))
      (.var (nL I.T (I.init.length + 4))))
    (fun _ _ => by simp [Fml.nodes, Term.nodes, Lt, Term.xor])
  have nE := expT_nodes I.T (I.init.length + 4) (2 ^ (2 * I.n + 3 - 1) - 1) (2 * I.n + 3 - 1)
  have nT := Fml.nodes_trL (L := Lt I.T (I.init.length + 4)) (by simp [Lt, Term.xor, Term.nodes])
    (phi2F I.T (2 * I.n + 3) (7 + 3 * I.T + (I.init.length + 4))
      (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4)) I.H I.V I.init)
  have n2 := phi2_nodes I.T (2 * I.n + 3) (7 + 3 * I.T + (I.init.length + 4))
    (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4)) I.H I.V I.init
  have hP : (reduceMSB I).phi2.nodes ≤ 3000 * (S * S) := by
    have hTT : I.T * I.T ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
    have hSS : S ≤ S * S := Nat.le_mul_of_pos_left S hS1
    have hME : (I.init.length + 4) * (3 * (2 * I.n + 3 - 1) + 3 + 1) ≤ (5 * S) * (13 * S) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h65 : (5 * S) * (13 * S) = 65 * (S * S) := by
      rw [Nat.mul_mul_mul_comm]
    simp only [reduceMSB, pinFml, Fml.nodes, Term.nodes, Term.xor] at nX nF nE nT ⊢
    omega
  have hNL : nL I.T (I.init.length + 4) + 6 + 6 * (2 * I.n) + 2 + 2 ≤ 28 * S := by
    unfold nL; omega
  have hNL1 : nL I.T (I.init.length + 4) + 6 + 6 * (2 * I.n) + 1 + 2 + 2 ≤ 29 * S := by
    unfold nL; omega
  have hXn : (Fml.eq (.and (.var (nL I.T (I.init.length + 4) + 4))
      (.and (.var (reduceMSB I).net.length)
        (.not (expT I.T (I.init.length + 4) (2 ^ ((reduceMSB I).E - 1) - 1)
          ((reduceMSB I).E - 1)))))
      (.const 0)).nodes ≤ 14 * S := by
    simp only [Fml.nodes, Term.nodes]
    simp only [reduceMSB] at nXe ⊢
    omega
  have hS3 : S ^ 3 = S * S * S := by simp [Nat.pow_succ]
  have hmul := Nat.mul_le_mul hP hNL
  have hmulX := Nat.mul_le_mul hXn hNL1
  have h84 : 3000 * (S * S) * (28 * S) = 84000 * (S * S * S) := by
    rw [Nat.mul_mul_mul_comm, Nat.mul_assoc]
  have h406 : 14 * S * (29 * S) = 406 * (S * S) := by
    rw [Nat.mul_mul_mul_comm]
  have hlen : (reduceMSBUext I).net.length = nL I.T (I.init.length + 4) + 6 + 6 * (2 * I.n) + 1 := by
    simp [reduceMSBUext, reduceMSB]
  have hp1 : (reduceMSBUext I).phi1.size = 5 := by
    simp [reduceMSBUext, Fml.trueF, trueF, Fml.size, Term.size, Nat.log2_zero]
  have hp2 : (reduceMSBUext I).phi2.size = (reduceMSB I).phi2.size +
      (Fml.eq (.and (.var (nL I.T (I.init.length + 4) + 4))
        (.and (.var (reduceMSB I).net.length)
          (.not (expT I.T (I.init.length + 4) (2 ^ ((reduceMSB I).E - 1) - 1)
            ((reduceMSB I).E - 1)))))
        (.const 0)).size + 1 := rfl
  have hSS : S * S ≤ S * S * S := Nat.le_mul_of_pos_right _ hS1
  have hSSS : S ≤ S * S * S := Nat.le_trans (Nat.le_mul_of_pos_left S hS1)
    (Nat.le_mul_of_pos_right _ hS1)
  rw [hlen, hp1, hp2, hS3]
  omega

end QFnnReach
