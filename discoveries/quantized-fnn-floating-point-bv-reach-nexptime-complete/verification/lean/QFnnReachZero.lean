import QFnnReachPaper
import QFnnReachSize

/-!
# A zero-robust encoding `reduceZ`

## The issue
In `reduce`, `phi1` pins `J` (input `0`) to the all-zero word and the free inputs to exponent
field `0`. If inputs may be the arithmetic zero `FZ.zero`, whose word is the all-zero word
(`FZ.word`), those pins no longer exclude it.

## The revision
`reduceZ` is `reduce` with every pinned exponent offset by `+1`: `J` is pinned to `const 2`
(the word of `2.0`: sign 0, exponent 1, mantissa 0), each free input to `(x & LOW) = const 2`
(sign 0, exponent exactly 1), and `X_a` to `const (2 * (a + 1))`. `net` and `phi2` are unchanged.
Every pin fixes a positive exponent, so it sets at least one exponent bit to `true` (the
exponent-1 pins set word index 1; a pin `2 * (a + 1)` with `a + 1` even sets a higher exponent
bit). The zero word is all `false`, so `phi1FZ` excludes `FZ.zero` for every input `v < d`
(`pinZ_iff`, `freeZ_iff`). Shift amounts are unchanged because only
exponent differences matter.

## Exponent range (arXiv:2605.29537 §2 vs §5)
§2 caps the exponent at `2^(E-1) - 1`; the §5 word encodes `0, ..., 2^E - 1`. `reduceZ` uses
`E = 2n + 3`, one bit more than `reduce`, so every exponent the reduction uses (`≤ p + 1`) is
`≤ 2^(E-1) - 1` (`p_succ_lt_two_pow_E`; equality at `n = 0`). `reduction_correct_sec2` needs the
rounding map to fix only the values with exponent `< 2^(E-1)` (`PaperArith p (E-1)`) and takes
inputs from that set; `reduction_correct_zero` is the §5 range on the same instance.

## The proof (`reduction_correct_zero`)
Inputs range over `FZ` (zero allowed) and outputs are computed by the paper semantics
(`paperNeuronZ`: rounded products `R.mulF (R.quant w) (xs j)`, left fold over any column
permutation, rounded bias, `relu_F`). Every atom of `phi2F` is `eqM` (masked by `LOW`) or `trueF`,
so `phi2F` only sees the mantissa positions of the output words (`phi2F_minv`). Halving every
exponent (`hlv`) maps a `reduceZ` assignment to a `reduce` assignment; exact sums double
(`val_dbl`), and each paper neuron at the doubled inputs is realised, after halving, by an `Arith`
at the halved inputs (`half_hout`). The generalised bridge `phi2_iff_out` then applies unchanged.

## Bit-order binding of BV literals
`Term.ev (.const c) i = c.testBit i` puts bit `i` of a BV literal at word index `i`. The word is
`s e_0 .. e_{E-1} m_1 .. m_p` (arXiv:2605.29537 §5; `bit` in `QFnnReachDefs`). That paper's
Lemma 13 automaton compares the `j`-th bit slice of the variables with `c_j`, and its Theorem 9
product construction reads the BV automaton and the float-word automaton in the same slice order,
so word index `i` and literal bit `i` are the same slice. Every literal of `reduceZ` is
`< 2^(E+1)` (`reduceZ_consts`), so it is an `O(n)`-bit binary constant (the grammar allows
`0 ≤ c ≤ 2^l - 1` in binary) that touches only the sign and exponent fields.
-/

namespace QFnnReach

/-! ## Definitions -/

/-- Input spec of `reduceZ`: `J = 2.0`, free inputs have sign 0 and exponent exactly 1,
`X_a = 2^(a+1)`. -/
def phi1FZ (T M E : Nat) (ex : Nat → Nat) : Fml :=
  .conj (.eq (.var 0) (.const 2))
    (.conj (allRange (6 + 3 * T) (fun u => .eq (.and (.var (u + 1)) (.const (LOW E))) (.const 2)))
      (allRange M (fun i => .eq (.var (7 + 3 * T + i)) (.const (2 * (ex i + 1))))))

/-- The zero-robust reduction: `reduce` with every pinned exponent offset by `+1` and one more
exponent bit (`E = 2n + 3`), so every exponent it uses (`≤ p + 1`) is `≤ 2^(E-1) - 1`, the §2 cap. -/
def reduceZ (I : TilingInst) : Inst where
  p := 4 ^ I.n + 2 ^ I.n
  E := 2 * I.n + 3
  d := 7 + 3 * I.T + (I.init.length + 4)
  phi1 := phi1FZ I.T (I.init.length + 4) (2 * I.n + 3) (mkExp I.n)
  net := netL I.T (I.init.length + 4)
  phi2 := phi2F I.T (2 * I.n + 3) (7 + 3 * I.T + (I.init.length + 4))
            (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4)) I.H I.V I.init

/-- `p`, `d` and the network are those of `reduce`. -/
theorem reduceZ_same (I : TilingInst) :
    (reduceZ I).p = (reduce I).p ∧ (reduceZ I).d = (reduce I).d ∧ (reduceZ I).net = (reduce I).net :=
  ⟨rfl, rfl, rfl⟩

/-- Paper neuron with `FZ` inputs (zero allowed). -/
def paperNeuronZ {p E : Nat} (R : PaperArith p E) (cols : List Nat) (nu : Neuron)
    (xs : Nat → FZ) : FZ :=
  reluF (R.addF (cols.foldl (fun acc j => R.addF acc (R.mulF (R.quant (nu.wt j)) (xs j)))
    (R.quant 0)) (R.quant nu.bias))

def paperOutputsZ {p E : Nat} (R : PaperArith p E) (ord : Nat → List Nat) (net : List Neuron)
    (xs : Nat → FZ) (v : Nat) : FZ :=
  match net[v]? with
  | some nu => paperNeuronZ R (ord v) nu xs
  | none => .zero

/-- `SatPaperOrd` with inputs ranging over `FZ` (the arithmetic zero is admissible). -/
def Inst.SatPaperZOrd (I : Inst) (R : PaperArith I.p I.E) (ord : Nat → List Nat) : Prop :=
  ∃ xs : Nat → FZ, (∀ v, v < I.d → (xs v).wf I.p I.E) ∧
    I.phi1.holds (1 + I.E + I.p) (fun v i => (xs v).word I.p I.E i) ∧
    I.phi2.holds (1 + I.E + I.p) (fun v i => (paperOutputsZ R ord I.net xs v).word I.p I.E i)

def Inst.SatPaperZ (I : Inst) (R : PaperArith I.p I.E) : Prop :=
  I.SatPaperZOrd R (fun _ => List.range I.d)

/-- The §2 exponent range `0 ≤ e ≤ 2^(E-1) - 1`: the rounding map fixes the values representable
with exponent `< 2^(E-1)` (`PaperArith p (E-1)`) and inputs lie in that range. Words are the §5
words with `E` exponent bits. -/
def Inst.SatSec2Ord (I : Inst) (R : PaperArith I.p (I.E - 1)) (ord : Nat → List Nat) : Prop :=
  ∃ xs : Nat → FZ, (∀ v, v < I.d → (xs v).wf I.p (I.E - 1)) ∧
    I.phi1.holds (1 + I.E + I.p) (fun v i => (xs v).word I.p I.E i) ∧
    I.phi2.holds (1 + I.E + I.p) (fun v i => (paperOutputsZ R ord I.net xs v).word I.p I.E i)

/-! ## Doubling and halving exponents -/

def dbl (x : Flt) : Flt := ⟨x.s, x.e + 1, x.k⟩
def hlv (x : Flt) : Flt := ⟨x.s, x.e - 1, x.k⟩

theorem hlv_dbl (x : Flt) : hlv (dbl x) = x := by
  cases x; simp [hlv, dbl]

theorem dbl_hlv {x : Flt} (h : 1 ≤ x.e) : dbl (hlv x) = x := by
  cases x; simp only [hlv, dbl, Flt.mk.injEq, true_and, and_true] at h ⊢; omega

theorem val_dbl (p : Nat) (x : Flt) : val p (dbl x) = 2 * val p x := by
  simp only [val, dbl]; rw [Nat.pow_succ, Nat.mul_comm (2 ^ x.e) 2, Nat.mul_assoc]

theorem bit_hlv (p E : Nat) (x : Flt) (i : Nat) (hi : E < i) : bit p E (hlv x) i = bit p E x i := by
  unfold bit hlv; simp [show i ≠ 0 by omega, show ¬ i ≤ E by omega]

/-- `X + y` with `X = 2^a` (`a ≥ 1`, mantissa 0) and `y` of exponent 0 has exponent `≤ a`. -/
theorem e_le_of_sum {p : Nat} {x y z : Flt} (hxk : x.k = 0) (hxe : 1 ≤ x.e) (hye : y.e = 0)
    (hyk : y.k < 2 ^ p) (h : val p z = val p x + val p y) : z.e ≤ x.e := by
  apply Nat.le_of_not_lt
  intro hlt
  have hQ : 2 ≤ 2 ^ x.e := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hxe
    simpa using this
  have hz : 2 * 2 ^ x.e ≤ 2 ^ z.e := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hlt
    rw [Nat.pow_succ] at this; omega
  have h1 : 2 * 2 ^ x.e * 2 ^ p ≤ val p z := by
    unfold val; exact Nat.mul_le_mul hz (Nat.le_add_right _ _)
  have h2 : val p x = 2 ^ x.e * 2 ^ p := by unfold val; rw [hxk, Nat.add_zero]
  have h3 : val p y = 2 ^ p + y.k := by unfold val; rw [hye, Nat.pow_zero, Nat.one_mul]
  have h4 : 2 * 2 ^ p ≤ 2 ^ x.e * 2 ^ p := Nat.mul_le_mul_right _ hQ
  rw [Nat.mul_assoc] at h1
  omega

/-! ## `FZ` inputs that are all non-zero reduce to `Flt` inputs -/

theorem foldl_congr' {α β : Type} (f g : α → β → α) :
    ∀ (L : List β) (a : α), (∀ j ∈ L, ∀ acc, f acc j = g acc j) → L.foldl f a = L.foldl g a
  | [], _, _ => rfl
  | j :: L, a, h => by
    simp only [List.foldl_cons]
    rw [h j (List.mem_cons_self ..)]
    exact foldl_congr' f g L _ (fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem paperNeuronZ_eq {p E : Nat} (R : PaperArith p E) (L : List Nat) (nu : Neuron)
    (xs : Nat → FZ) (xf : Nat → Flt) (h : ∀ j ∈ L, xs j = .f (xf j)) :
    paperNeuronZ R L nu xs = paperNeuron R L nu xf := by
  unfold paperNeuronZ paperNeuron
  rw [foldl_congr' (fun acc j => R.addF acc (R.mulF (R.quant (nu.wt j)) (xs j)))
    (fun acc j => R.addF acc (R.mulF (R.quant (nu.wt j)) (.f (xf j)))) L _
    (fun j hj acc => by simp only [h j hj])]

theorem toFlt_wf {p E : Nat} {z : FZ} (h : z.wf p E) : z.toFlt.wf p E := by
  cases z with
  | zero => exact ⟨Nat.two_pow_pos E, Nat.two_pow_pos p⟩
  | f x => exact h

/-! ## The input spec excludes zero -/

theorem pinZ_iff {p E a c : Nat} {z : FZ} (hz : z.wf p E) (ha1 : 1 ≤ a) (ha : a < 2 ^ E)
    (hc : c = 2 * a) :
    (∀ i, i < 1 + E + p → z.word p E i = c.testBit i) ↔ z = .f ⟨false, a, 0⟩ := by
  subst hc
  simp only [word_toFlt]
  rw [pin_iff (toFlt_wf hz) ha]
  cases z with
  | zero =>
    constructor
    · intro h; simp [FZ.toFlt] at h; omega
    · intro h; cases h
  | f x => simp [FZ.toFlt]

def sx (x : Flt) : Flt := ⟨x.s, x.e, 0⟩

theorem freeZ_iff {p E a c : Nat} {z : FZ} (hz : z.wf p E) (ha1 : 1 ≤ a) (ha : a < 2 ^ E)
    (hc : c = 2 * a) :
    (∀ i, i < 1 + E + p → (z.word p E i && (LOW E).testBit i) = c.testBit i) ↔
      ∃ x, z = .f x ∧ x.s = false ∧ x.e = a := by
  subst hc
  have hx'w : (sx z.toFlt).wf p E := ⟨(toFlt_wf hz).1, Nat.two_pow_pos p⟩
  have hpt : ∀ i, (z.word p E i && (LOW E).testBit i) = bit p E (sx z.toFlt) i := by
    intro i
    rw [word_toFlt, testBit_LOW]
    unfold bit
    by_cases h0 : i = 0
    · rw [ifP h0, ifP h0, decide_eq_true (by omega : i < E + 1), Bool.and_true]; rfl
    · by_cases hE : i ≤ E
      · rw [ifN h0, ifP hE, ifN h0, ifP hE, decide_eq_true (by omega : i < E + 1), Bool.and_true]
        rfl
      · rw [ifN h0, ifN hE, ifN h0, ifN hE, decide_eq_false (by omega : ¬ i < E + 1),
          Bool.and_false]
        split <;> simp [sx]
  simp only [hpt]
  rw [pin_iff hx'w ha]
  cases z with
  | zero => simp [sx, FZ.toFlt]; omega
  | f x => simp [sx, FZ.toFlt]

theorem phi1Z_iff {p E T M : Nat} {ex : Nat → Nat} (xs : Nat → FZ)
    (hwf : ∀ v, v < 7 + 3 * T + M → (xs v).wf p E) (hE1 : 1 < 2 ^ E)
    (hexE : ∀ i, i < M → ex i + 1 < 2 ^ E) :
    (phi1FZ T M E ex).holds (1 + E + p) (fun v i => (xs v).word p E i) ↔
      (xs 0 = .f ⟨false, 1, 0⟩ ∧
        (∀ u, u < 6 + 3 * T → ∃ x, xs (u + 1) = .f x ∧ x.s = false ∧ x.e = 1) ∧
        ∀ i, i < M → xs (7 + 3 * T + i) = .f ⟨false, ex i + 1, 0⟩) := by
  simp only [phi1FZ, Fml.holds, holds_allRange, Term.ev]
  apply and_congr
  · exact pinZ_iff (a := 1) (hwf 0 (by omega)) (Nat.le_refl 1) hE1 rfl
  apply and_congr
  · exact forall_congr' fun u => imp_congr_right fun _ =>
      freeZ_iff (a := 1) (hwf (u + 1) (by omega)) (Nat.le_refl 1) hE1 rfl
  · exact forall_congr' fun i => imp_congr_right fun hi =>
      pinZ_iff (hwf _ (by omega)) (Nat.le_add_left 1 _) (hexE i hi) rfl

/-! ## `phi2F` only sees mantissa positions -/

/-- `f` is invariant under changes of word indices `≤ E` (sign and exponent fields). -/
def MInv (E l : Nat) (f : Fml) : Prop :=
  ∀ σ σ' : Nat → Nat → Bool, (∀ v i, E < i → σ v i = σ' v i) → (f.holds l σ ↔ f.holds l σ')

theorem Term.ev_congr {σ σ' : Nat → Nat → Bool} {i : Nat} (h : ∀ v, σ v i = σ' v i) :
    ∀ t : Term, t.ev σ i = t.ev σ' i
  | .var v => h v
  | .const _ => rfl
  | .not t => by simp only [Term.ev, Term.ev_congr h t]
  | .and a b => by simp only [Term.ev, Term.ev_congr h a, Term.ev_congr h b]
  | .or a b => by simp only [Term.ev, Term.ev_congr h a, Term.ev_congr h b]

theorem minv_eqM {E l : Nat} (a b : Term) : MInv E l (eqM E a b) := by
  intro σ σ' h
  have key : ∀ t i, (Term.or t (.const (LOW E))).ev σ i = (Term.or t (.const (LOW E))).ev σ' i := by
    intro t i
    by_cases hi : E < i
    · simp only [Term.ev]; rw [Term.ev_congr (fun v => h v i hi) t]
    · simp [Term.ev, testBit_LOW, show i < E + 1 by omega]
  simp only [eqM, Fml.holds, key]

theorem minv_trueF {E l : Nat} : MInv E l trueF :=
  fun _ _ _ => ⟨fun _ => holds_trueF, fun _ => holds_trueF⟩

theorem minv_conj {E l : Nat} {f g : Fml} (hf : MInv E l f) (hg : MInv E l g) :
    MInv E l (.conj f g) := by
  intro σ σ' h
  simp only [Fml.holds]
  exact and_congr (hf σ σ' h) (hg σ σ' h)

theorem minv_allRange {E l n : Nat} {f : Nat → Fml} (hf : ∀ i, MInv E l (f i)) :
    MInv E l (allRange n f) := by
  intro σ σ' h
  rw [holds_allRange, holds_allRange]
  exact forall_congr' fun i => imp_congr_right fun _ => hf i σ σ' h

theorem minv_ite {E l : Nat} {c : Prop} [Decidable c] {f g : Fml} (hf : MInv E l f)
    (hg : MInv E l g) : MInv E l (if c then f else g) := by
  split
  · exact hf
  · exact hg

theorem phi2F_minv (l T E D Z : Nat) (H V : Nat → Nat → Bool) (init : List Nat) :
    MInv E l (phi2F T E D Z H V init) := by
  simp only [phi2F, spF]
  repeat' first
    | apply minv_conj
    | apply minv_allRange
    | apply minv_eqM
    | apply minv_trueF
    | apply minv_ite
    | intro

/-! ## Each doubled paper neuron, halved, is realised by an `Arith` at the halved inputs -/

theorem netFn_args' (T M v : Nat) (hM : 2 ≤ M) (hv : v < 7 + 3 * T + M + M + 3 + 2 * T) :
    (∃ u, netFn T M v = .copy u ∧ u < 7 + 3 * T + M) ∨
    (∃ a b, netFn T M v = .add a b ∧ 7 + 3 * T ≤ a ∧ a < 7 + 3 * T + M ∧ b < 7 + 3 * T) := by
  unfold netFn
  repeat' split
  all_goals first
    | (left; exact ⟨_, rfl, by omega⟩)
    | (right; exact ⟨_, _, rfl, by omega, by omega, by omega⟩)

theorem half_hout {p E Ea T M : Nat} (R : PaperArith p Ea) (ord : Nat → List Nat) (ys : Nat → Flt)
    (hM : 2 ≤ M)
    (hord : ∀ v, (ord v).Perm (List.range (7 + 3 * T + M)))
    (hwf : ∀ v, v < 7 + 3 * T + M → (ys v).wf p E)
    (hsgn : ∀ v, v < 7 + 3 * T + M → (ys v).s = false)
    (hlo : ∀ v, v < 7 + 3 * T → (ys v).e = 0)
    (hhi : ∀ v, 7 + 3 * T ≤ v → v < 7 + 3 * T + M →
      (ys v).k = 0 ∧ 1 ≤ (ys v).e ∧ (ys v).e ≤ p)
    (hpEa : p + 1 < 2 ^ Ea) :
    ∀ v, v < 7 + 3 * T + M + M + 3 + 2 * T → ∃ A : Arith p E,
      hlv (paperOutputs R ord (netL T M) (fun j => dbl (ys j)) v).toFlt = (netFn T M v).eval A ys := by
  intro v hv
  have hget : paperOutputs R ord (netL T M) (fun j => dbl (ys j)) v =
      paperNeuron R (ord v) (netFn T M v) (fun j => dbl (ys j)) := by
    unfold paperOutputs netL
    rw [List.getElem?_map, List.getElem?_range hv]
    rfl
  have hnd : (ord v).Nodup := (hord v).nodup_iff.mpr List.nodup_range
  have hmem : ∀ u, u < 7 + 3 * T + M → u ∈ ord v := fun u hu =>
    (hord v).mem_iff.mpr (List.mem_range.mpr hu)
  have hdw : ∀ u, u < 7 + 3 * T + M → (dbl (ys u)).wf p Ea := by
    intro u hu
    refine ⟨?_, (hwf u hu).2⟩
    show (ys u).e + 1 < 2 ^ Ea
    by_cases h : u < 7 + 3 * T
    · rw [hlo u h]; omega
    · have := (hhi u (by omega) hu).2.2; omega
  rw [hget]
  rcases netFn_args' T M v hM hv with ⟨u, hu, hud⟩ | ⟨a, b, hab, ha1, ha, hb⟩
  · rw [hu]
    refine ⟨mkCopyA (ys u) (ys u) (fun _ _ => rfl), ?_⟩
    rw [paper_copy R _ hnd u (hmem u hud) (fun j => dbl (ys j)) (hsgn u hud) (hdw u hud)]
    simp [Neuron.eval, mkCopyA, FZ.toFlt, hlv_dbl]
  · rw [hab]
    obtain ⟨hak, hae1, haep⟩ := hhi a ha1 ha
    refine ⟨mkAddA (ys a) (ys b)
      (hlv (paperNeuron R (ord v) (.add a b) (fun j => dbl (ys j))).toFlt)
      (fun z _ _ hz hzw hval => ?_), ?_⟩
    · have hze := e_le_of_sum hak hae1 (hlo b hb) (hwf b (by omega)).2 hval
      rw [paper_add R _ hnd a b (by omega) (hmem a ha) (hmem b (by omega)) (fun j => dbl (ys j))
        (hsgn a ha) (hsgn b (by omega)) (hdw a ha) (hdw b (by omega)) (dbl z) hz
        ⟨show z.e + 1 < 2 ^ Ea by omega, hzw.2⟩
        (by show val p (dbl z) = val p (dbl (ys a)) + val p (dbl (ys b))
            rw [val_dbl, val_dbl, val_dbl, hval, Nat.mul_add])]
      simp [FZ.toFlt, hlv_dbl]
    · simp [Neuron.eval, mkAddA]

/-! ## The output spec under doubled inputs -/

theorem hexr_of {p W N : Nat} {ex : Nat → Nat} {M : Nat} (hW : 1 ≤ W) (hN : N = W * W)
    (hp : p = N + W) (hex0 : ex 0 = 1) (hex1 : ex 1 = W) (hex2 : ex 2 = N) (hex3 : ex 3 = p)
    (hexc : ∀ c, ex (4 + c) = c + 1) (hMW : M ≤ W + 4) :
    ∀ i, i < M → 1 ≤ ex i ∧ ex i ≤ p := by
  have hNW : W ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left W hW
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

theorem phi2Z_core {p W N E Ea T M : Nat} {H V : Nat → Nat → Bool} {init : List Nat}
    {ex : Nat → Nat} (R : PaperArith p Ea) (ord : Nat → List Nat)
    (hord : ∀ v, (ord v).Perm (List.range (7 + 3 * T + M)))
    (hW : 1 ≤ W) (hN : N = W * W) (hp : p = N + W) (hpE : p < 2 ^ E)
    (hM : M = init.length + 4) (hm : init.length ≤ W) (hT : ∀ t ∈ init, t < T)
    (hex0 : ex 0 = 1) (hex1 : ex 1 = W) (hex2 : ex 2 = N) (hex3 : ex 3 = p)
    (hexc : ∀ c, ex (4 + c) = c + 1) (hpEa : p + 1 < 2 ^ Ea)
    (ys : Nat → Flt) (xs : Nat → FZ)
    (hwf : ∀ v, v < 7 + 3 * T + M → (ys v).wf p E)
    (hJ : ys 0 = ⟨false, 0, 0⟩)
    (hfree : ∀ u, u < 6 + 3 * T → (ys (u + 1)).s = false ∧ (ys (u + 1)).e = 0)
    (hX : ∀ i, i < M → ys (7 + 3 * T + i) = ⟨false, ex i, 0⟩)
    (hxs : ∀ v, v < 7 + 3 * T + M → xs v = .f (dbl (ys v))) :
    (phi2F T E (7 + 3 * T + M) (7 + 3 * T + M + M) H V init).holds (1 + E + p)
        (fun v i => (paperOutputsZ R ord (netL T M) xs v).word p E i) ↔
      GoodP p W N T H V init (fun v j => mb p (ys v) j) := by
  have hM2 : 2 ≤ M := by omega
  have hexr := hexr_of (M := M) hW hN hp hex0 hex1 hex2 hex3 hexc (by omega)
  have heq : ∀ v, paperOutputsZ R ord (netL T M) xs v =
      paperOutputs R ord (netL T M) (fun j => dbl (ys j)) v := by
    intro v
    unfold paperOutputsZ paperOutputs
    cases (netL T M)[v]? with
    | none => rfl
    | some nu =>
      exact paperNeuronZ_eq R _ nu xs _
        (fun j hj => hxs j (List.mem_range.mp ((hord v).mem_iff.mp hj)))
  have hlo : ∀ v, v < 7 + 3 * T → (ys v).e = 0 := by
    intro v hv
    by_cases h0 : v = 0
    · subst h0; rw [hJ]
    · have := (hfree (v - 1) (by omega)).2
      rwa [show v - 1 + 1 = v by omega] at this
  have hhi : ∀ v, 7 + 3 * T ≤ v → v < 7 + 3 * T + M →
      (ys v).k = 0 ∧ 1 ≤ (ys v).e ∧ (ys v).e ≤ p := by
    intro v h1 h2
    have := hX (v - (7 + 3 * T)) (by omega)
    rw [show 7 + 3 * T + (v - (7 + 3 * T)) = v by omega] at this
    rw [this]
    exact ⟨rfl, (hexr _ (by omega)).1, (hexr _ (by omega)).2⟩
  simp only [heq, word_toFlt]
  refine (phi2F_minv _ _ _ _ _ _ _ _ _ _
    (fun v i hi => (bit_hlv p E _ i hi).symm)).trans ?_
  exact phi2_iff_out _ ys hW hN hp hpE hM hm hT hex0 hex1 hex2 hex3 hexc hwf hJ hfree hX
    (half_hout R ord ys hM2 hord hwf (sgn_of ys hJ hfree hX) hlo hhi hpEa)

/-! ## Assembly -/

theorem main_gen_zero {p W N E Ea T M : Nat} {H V : Nat → Nat → Bool} {init : List Nat}
    {ex : Nat → Nat} (R : PaperArith p Ea) (ord : Nat → List Nat)
    (hord : ∀ v, (ord v).Perm (List.range (7 + 3 * T + M)))
    (hW : 1 ≤ W) (hN : N = W * W) (hp : p = N + W) (hpE1 : p + 1 < 2 ^ E) (hpEa : p + 1 < 2 ^ Ea)
    (hM : M = init.length + 4) (hm : init.length ≤ W) (hT : ∀ t ∈ init, t < T)
    (hex0 : ex 0 = 1) (hex1 : ex 1 = W) (hex2 : ex 2 = N) (hex3 : ex 3 = p)
    (hexc : ∀ c, ex (4 + c) = c + 1) :
    (∃ xs : Nat → FZ, (∀ v, v < 7 + 3 * T + M → (xs v).wf p E) ∧
      (phi1FZ T M E ex).holds (1 + E + p) (fun v i => (xs v).word p E i) ∧
      (phi2F T E (7 + 3 * T + M) (7 + 3 * T + M + M) H V init).holds (1 + E + p)
        (fun v i => (paperOutputsZ R ord (netL T M) xs v).word p E i)) ↔ SolvW W T H V init := by
  have hpE : p < 2 ^ E := by omega
  have hexr := hexr_of (M := M) hW hN hp hex0 hex1 hex2 hex3 hexc (by omega)
  have hexE1 : ∀ i, i < M → ex i + 1 < 2 ^ E := fun i hi => by have := (hexr i hi).2; omega
  have hE1 : 1 < 2 ^ E := by omega
  constructor
  · rintro ⟨xs, hwf, h1, h2⟩
    obtain ⟨hJ, hfree, hX⟩ := (phi1Z_iff xs hwf hE1 hexE1).mp h1
    let ys : Nat → Flt := fun v => hlv (xs v).toFlt
    have hxs : ∀ v, v < 7 + 3 * T + M → xs v = .f (dbl (ys v)) := by
      intro v hv
      have key : ∃ x, xs v = .f x ∧ 1 ≤ x.e := by
        by_cases h0 : v = 0
        · subst h0; exact ⟨_, hJ, Nat.le_refl 1⟩
        by_cases h1 : v < 7 + 3 * T
        · obtain ⟨x, hx, _, he⟩ := hfree (v - 1) (by omega)
          rw [show v - 1 + 1 = v by omega] at hx
          exact ⟨x, hx, by omega⟩
        · have := hX (v - (7 + 3 * T)) (by omega)
          rw [show 7 + 3 * T + (v - (7 + 3 * T)) = v by omega] at this
          exact ⟨_, this, Nat.le_add_left 1 _⟩
      obtain ⟨x, hx, he⟩ := key
      show xs v = .f (dbl (hlv (xs v).toFlt))
      rw [hx]
      simp only [FZ.toFlt]
      rw [dbl_hlv he]
    have hwfy : ∀ v, v < 7 + 3 * T + M → (ys v).wf p E := by
      intro v hv
      have h := hwf v hv
      rw [hxs v hv] at h
      exact ⟨Nat.lt_of_succ_lt h.1, h.2⟩
    have hJy : ys 0 = ⟨false, 0, 0⟩ := by
      show hlv (xs 0).toFlt = _; rw [hJ]; rfl
    have hfreey : ∀ u, u < 6 + 3 * T → (ys (u + 1)).s = false ∧ (ys (u + 1)).e = 0 := by
      intro u hu
      obtain ⟨x, hx, hs, he⟩ := hfree u hu
      show (hlv (xs (u + 1)).toFlt).s = false ∧ (hlv (xs (u + 1)).toFlt).e = 0
      rw [hx]; simp [hlv, FZ.toFlt, hs, he]
    have hXy : ∀ i, i < M → ys (7 + 3 * T + i) = ⟨false, ex i, 0⟩ := by
      intro i hi
      show hlv (xs _).toFlt = _
      rw [hX i hi]; simp [hlv, FZ.toFlt]
    have g := (phi2Z_core R ord hord hW hN hp hpE hM hm hT hex0 hex1 hex2 hex3 hexc hpEa
      ys xs hwfy hJy hfreey hXy hxs).mp h2
    exact good_solvable hW hN hp hm hT g
  · rintro ⟨τ, hτ, hinit, hH, hV⟩
    let ys : Nat → Flt := fun v =>
      ⟨false, if 7 + 3 * T ≤ v then ex (v - (7 + 3 * T)) else 0, kOf p (Pw p W N T τ v)⟩
    have hk0 : ∀ v, (v = 0 ∨ 7 + 3 * T ≤ v) → kOf p (Pw p W N T τ v) = 0 := by
      intro v hv
      unfold kOf
      apply natOfBits_false
      intro i
      simp [Pw, P0_out hv]
    have hle : ∀ v, v < 7 + 3 * T + M → (ys v).e ≤ p := by
      intro v hv
      show (if 7 + 3 * T ≤ v then ex (v - (7 + 3 * T)) else 0) ≤ p
      split
      · exact (hexr _ (by omega)).2
      · exact Nat.zero_le _
    have hwf : ∀ v, v < 7 + 3 * T + M → (ys v).wf p E := fun v hv =>
      ⟨by have := hle v hv; omega, kOf_lt p _⟩
    have hJ : ys 0 = ⟨false, 0, 0⟩ := by
      show (⟨false, if 7 + 3 * T ≤ 0 then ex (0 - (7 + 3 * T)) else 0,
        kOf p (Pw p W N T τ 0)⟩ : Flt) = ⟨false, 0, 0⟩
      rw [hk0 0 (Or.inl rfl), ifN (by omega)]
    have hfree : ∀ u, u < 6 + 3 * T → (ys (u + 1)).s = false ∧ (ys (u + 1)).e = 0 := by
      intro u _
      refine ⟨rfl, ?_⟩
      show (if 7 + 3 * T ≤ u + 1 then ex (u + 1 - (7 + 3 * T)) else 0) = 0
      rw [ifN (by omega)]
    have hX : ∀ i, i < M → ys (7 + 3 * T + i) = ⟨false, ex i, 0⟩ := by
      intro i _
      show (⟨false, if 7 + 3 * T ≤ 7 + 3 * T + i then ex (7 + 3 * T + i - (7 + 3 * T)) else 0,
        kOf p (Pw p W N T τ (7 + 3 * T + i))⟩ : Flt) = ⟨false, ex i, 0⟩
      rw [hk0 _ (Or.inr (by omega)), ifP (by omega), show 7 + 3 * T + i - (7 + 3 * T) = i by omega]
    have hF : (fun v j => mb p (ys v) j) = Pw p W N T τ := by
      funext v j
      show mb p ⟨false, _, kOf p (Pw p W N T τ v)⟩ j = Pw p W N T τ v j
      rw [mb_kOf]
      unfold Pw
      cases decide (1 ≤ j ∧ j ≤ p) <;> rfl
    let xs : Nat → FZ := fun v => .f (dbl (ys v))
    have hwfx : ∀ v, v < 7 + 3 * T + M → (xs v).wf p E := fun v hv =>
      ⟨show (ys v).e + 1 < 2 ^ E by have := hle v hv; omega, (hwf v hv).2⟩
    refine ⟨xs, hwfx, (phi1Z_iff xs hwfx hE1 hexE1).mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · show FZ.f (dbl (ys 0)) = _; rw [hJ]; rfl
    · intro u hu
      exact ⟨dbl (ys (u + 1)), rfl, (hfree u hu).1, by simp [dbl, (hfree u hu).2]⟩
    · intro i hi
      show FZ.f (dbl (ys _)) = _; rw [hX i hi]; rfl
    · apply (phi2Z_core R ord hord hW hN hp hpE hM hm hT hex0 hex1 hex2 hex3 hexc hpEa
        ys xs hwf hJ hfree hX (fun _ _ => rfl)).mpr
      rw [hF]
      exact complete_good hW hN hp hm hτ hinit hH hV

/-- `p + 1 ≤ 2^(E-1) - 1` for `E = 2n + 3`, with equality at `n = 0`. -/
theorem p_succ_lt_two_pow_E (n : Nat) : 4 ^ n + 2 ^ n + 1 < 2 ^ (2 * n + 2) := by
  have h1 : 2 ^ (2 * n + 2) = (2 ^ 2) ^ n * 2 ^ 2 := by rw [Nat.pow_add, Nat.pow_mul]
  have h1' : (2 ^ 2) ^ n * 2 ^ 2 = 4 ^ n * 4 := rfl
  have h2 : 2 ^ n ≤ 4 ^ n := by rw [four_pow]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos n)
  have h3 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

theorem p_succ_lt_two_pow_EZ (n : Nat) : 4 ^ n + 2 ^ n + 1 < 2 ^ (2 * n + 3) := by
  have := p_succ_lt_two_pow_E n
  have : 2 ^ (2 * n + 2) ≤ 2 ^ (2 * n + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Zero-robust reduction, any summation order.** Inputs range over `FZ` (the arithmetic zero
is admissible), outputs follow the paper semantics with any rounding map fixing representable
values and any per-neuron column permutation. -/
theorem reduction_correct_zero (I : TilingInst) (hI : I.wf)
    (R : PaperArith (reduceZ I).p (reduceZ I).E) (ord : Nat → List Nat)
    (hord : ∀ v, (ord v).Perm (List.range (reduceZ I).d)) :
    (reduceZ I).SatPaperZOrd R ord ↔ I.Solvable :=
  main_gen_zero (W := 2 ^ I.n) (N := 4 ^ I.n) (M := I.init.length + 4) (ex := mkExp I.n)
    (T := I.T) (H := I.H) (V := I.V) (init := I.init) R ord hord
    Nat.one_le_two_pow (four_pow I.n) rfl (p_succ_lt_two_pow_EZ I.n) (p_succ_lt_two_pow_EZ I.n)
    rfl hI.1 hI.2 (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp, reduceZ])
    (mkExp_add4 I.n)

/-- The standard left fold over columns `0, ..., d-1`. -/
theorem reduction_correct_zero_std (I : TilingInst) (hI : I.wf)
    (R : PaperArith (reduceZ I).p (reduceZ I).E) :
    (reduceZ I).SatPaperZ R ↔ I.Solvable :=
  reduction_correct_zero I hI R _ (fun _ => List.Perm.refl _)

/-! ## Constants and size of `reduceZ` -/

theorem phi1Z_ok (T M E : Nat) (ex : Nat → Nat) (Bv : Nat) (hB : 7 + 3 * T + M ≤ Bv)
    (hE : 1 ≤ E) (hex : ∀ i, i < M → ex i + 1 < 2 ^ E) : (phi1FZ T M E ex).ok Bv (E + 1) := by
  have h4 : 4 ≤ 2 ^ (E + 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ E + 1 by omega)
    simpa using this
  simp only [phi1FZ, Fml.ok, Term.ok, allRange_ok, LOW_lt]
  refine ⟨⟨by omega, by omega⟩, fun u hu => ⟨⟨by omega, trivial⟩, by omega⟩,
    fun i hi => ⟨by omega, ?_⟩⟩
  have := hex i hi
  rw [Nat.pow_succ]; omega

theorem phi1Z_nodes (T M E : Nat) (ex : Nat → Nat) :
    (phi1FZ T M E ex).nodes ≤ 18 * T + 4 * M + 50 := by
  have h1 := allRange_nodes (6 + 3 * T) 5
    (fun u => .eq (.and (.var (u + 1)) (.const (LOW E))) (.const 2))
    (fun _ _ => by simp [Fml.nodes, Term.nodes])
  have h2 := allRange_nodes M 3 (fun i => .eq (.var (7 + 3 * T + i)) (.const (2 * (ex i + 1))))
    (fun _ _ => by simp [Fml.nodes, Term.nodes])
  simp only [phi1FZ, Fml.nodes, Term.nodes]
  omega

theorem mkExp_le_p (n m i : Nat) (hm : m ≤ 2 ^ n) (hi : i < m + 4) :
    mkExp n i ≤ 4 ^ n + 2 ^ n := by
  have h2 : 2 ^ n ≤ 4 ^ n := by rw [four_pow]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos n)
  have h3 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  unfold mkExp
  repeat' split
  all_goals omega

theorem reduceZ_phi1_ok (I : TilingInst) (hI : I.wf) :
    (reduceZ I).phi1.ok (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4) + 3 + 2 * I.T)
      ((reduceZ I).E + 1) :=
  phi1Z_ok _ _ _ _ _ (by omega) (by simp [reduceZ]) (fun i hi => by
    have := mkExp_le_p I.n I.init.length i hI.1 hi
    have := p_succ_lt_two_pow_EZ I.n
    have h5 : 2 ^ (reduceZ I).E = 2 ^ (2 * I.n + 3) := rfl
    omega)

theorem reduceZ_phi2_ok (I : TilingInst) (hI : I.wf) :
    (reduceZ I).phi2.ok (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4) + 3 + 2 * I.T)
      ((reduceZ I).E + 1) :=
  phi2_ok _ _ _ _ _ _ (Nat.le_refl _) hI.2

/-- Every constant in `phi1`/`phi2` of `reduceZ` is `< 2^(E+1)` (an `O(n)`-bit constant that
touches only the sign and exponent fields). -/
theorem reduceZ_consts (I : TilingInst) (hI : I.wf) :
    ∀ c ∈ (reduceZ I).phi1.consts ++ (reduceZ I).phi2.consts, c < 2 ^ ((reduceZ I).E + 1) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact Fml.ok_consts _ (reduceZ_phi1_ok I hI) c hc
  · exact Fml.ok_consts _ (reduceZ_phi2_ok I hI) c hc

/-- Polynomial (cubic) size of `reduceZ I`, with the same constant as `reduce_size`. -/
theorem reduceZ_size (I : TilingInst) (hI : I.wf) :
    (reduceZ I).phi1.size + (reduceZ I).phi2.size + (reduceZ I).net.length ≤
      12000 * (I.T + I.init.length + I.n + 1) ^ 3 := by
  have s1 := Fml.size_le _ (reduceZ_phi1_ok I hI)
  have s2 := Fml.size_le _ (reduceZ_phi2_ok I hI)
  have n1 := phi1Z_nodes I.T (I.init.length + 4) (2 * I.n + 3) (mkExp I.n)
  have n2 := phi2_nodes I.T (2 * I.n + 3) (7 + 3 * I.T + (I.init.length + 4))
    (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4)) I.H I.V I.init
  have hnet : (reduceZ I).net.length =
      7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4) + 3 + 2 * I.T :=
    reduce_net_length I
  rw [hnet]
  simp only [reduceZ] at s1 s2 ⊢
  generalize hK : I.T + I.init.length + I.n + 1 = K
  have hTK : I.T ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have hTT : I.T * I.T ≤ K * K := Nat.mul_le_mul hTK hTK
  have hKK : K ≤ K * K := Nat.le_mul_of_pos_left K hK1
  generalize hS : 7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4) + 3 + 2 * I.T +
    (2 * I.n + 3 + 1) + 2 = S at s1 s2
  have hS24 : S ≤ 24 * K := by omega
  have hN : (phi1FZ I.T (I.init.length + 4) (2 * I.n + 3) (mkExp I.n)).nodes +
      (phi2F I.T (2 * I.n + 3) (7 + 3 * I.T + (I.init.length + 4))
        (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4)) I.H I.V I.init).nodes ≤
      480 * (K * K) := by omega
  have hP := Nat.mul_le_mul hN hS24
  have hK3 : K ^ 3 = K * K * K := by simp [Nat.pow_succ]
  have hE : 480 * (K * K) * (24 * K) = 11520 * (K * K * K) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [Nat.add_mul] at hP
  rw [hK3]
  have : K ≤ K * K * K := Nat.le_trans hKK (Nat.le_mul_of_pos_right _ hK1)
  omega

/-! ## The §2 exponent range -/

theorem FZ.wf_mono {p E E' : Nat} {z : FZ} (h : E ≤ E') (hz : z.wf p E) : z.wf p E' := by
  cases z with
  | zero => trivial
  | f x => exact ⟨Nat.lt_of_lt_of_le hz.1 (Nat.pow_le_pow_right (by decide) h), hz.2⟩

/-- Inputs satisfying `phi1FZ` have exponents `1` or `ex i + 1`, hence lie in any range that
contains those. -/
theorem phi1Z_narrow {p E Ea T M : Nat} {ex : Nat → Nat} (xs : Nat → FZ)
    (hwf : ∀ v, v < 7 + 3 * T + M → (xs v).wf p E) (hE1 : 1 < 2 ^ E) (hEa1 : 1 < 2 ^ Ea)
    (hexE : ∀ i, i < M → ex i + 1 < 2 ^ E) (hexEa : ∀ i, i < M → ex i + 1 < 2 ^ Ea)
    (h1 : (phi1FZ T M E ex).holds (1 + E + p) (fun v i => (xs v).word p E i)) :
    ∀ v, v < 7 + 3 * T + M → (xs v).wf p Ea := by
  obtain ⟨hJ, hfree, hX⟩ := (phi1Z_iff xs hwf hE1 hexE).mp h1
  intro v hv
  by_cases h0 : v = 0
  · subst h0; rw [hJ]; exact ⟨hEa1, Nat.two_pow_pos p⟩
  by_cases h1 : v < 7 + 3 * T
  · obtain ⟨x, hx, _, he⟩ := hfree (v - 1) (by omega)
    have hw := hwf v hv
    rw [show v - 1 + 1 = v by omega] at hx
    rw [hx] at hw ⊢
    exact ⟨by rw [he]; exact hEa1, hw.2⟩
  · have := hX (v - (7 + 3 * T)) (by omega)
    rw [show 7 + 3 * T + (v - (7 + 3 * T)) = v by omega] at this
    rw [this]
    exact ⟨hexEa _ (by omega), Nat.two_pow_pos p⟩

/-- **§2 exponent range, any summation order.** The rounding map need only fix values with
exponent `≤ 2^(E-1) - 1` (§2's cap), and inputs range over that set (plus the arithmetic zero);
words are §5 words with `E = 2n + 3` exponent bits. Includes the boundary `n = 0`, where the
largest pinned exponent `p + 1 = 3` equals the cap `2^(E-1) - 1 = 3`. -/
theorem reduction_correct_sec2 (I : TilingInst) (hI : I.wf)
    (R : PaperArith (reduceZ I).p ((reduceZ I).E - 1)) (ord : Nat → List Nat)
    (hord : ∀ v, (ord v).Perm (List.range (reduceZ I).d)) :
    (reduceZ I).SatSec2Ord R ord ↔ I.Solvable := by
  have hEa : (reduceZ I).E - 1 = 2 * I.n + 2 := rfl
  have key := main_gen_zero (W := 2 ^ I.n) (N := 4 ^ I.n) (M := I.init.length + 4)
    (ex := mkExp I.n) (E := 2 * I.n + 3) (Ea := (reduceZ I).E - 1)
    (T := I.T) (H := I.H) (V := I.V) (init := I.init) R ord hord
    Nat.one_le_two_pow (four_pow I.n) rfl (p_succ_lt_two_pow_EZ I.n)
    (by rw [hEa]; exact p_succ_lt_two_pow_E I.n)
    rfl hI.1 hI.2 (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp, reduceZ])
    (mkExp_add4 I.n)
  have hex : ∀ i, i < I.init.length + 4 → mkExp I.n i + 1 ≤ 4 ^ I.n + 2 ^ I.n + 1 := fun i hi =>
    Nat.succ_le_succ (mkExp_le_p I.n I.init.length i hI.1 hi)
  have hb := p_succ_lt_two_pow_E I.n
  have hbZ := p_succ_lt_two_pow_EZ I.n
  refine Iff.trans ?_ key
  constructor
  · rintro ⟨xs, hwf, h1, h2⟩
    exact ⟨xs, fun v hv => FZ.wf_mono (by rw [hEa]; omega) (hwf v hv), h1, h2⟩
  · rintro ⟨xs, hwf, h1, h2⟩
    refine ⟨xs, phi1Z_narrow xs hwf (Nat.one_lt_two_pow (by omega))
      (by rw [hEa]; exact Nat.one_lt_two_pow (by omega)) (fun i hi => by have := hex i hi; omega)
      (fun i hi => by rw [hEa]; have := hex i hi; omega) h1, h1, h2⟩

end QFnnReach

#print axioms QFnnReach.reduction_correct_zero
#print axioms QFnnReach.reduction_correct_zero_std
#print axioms QFnnReach.reduction_correct_sec2
#print axioms QFnnReach.reduceZ_consts
#print axioms QFnnReach.reduceZ_size
