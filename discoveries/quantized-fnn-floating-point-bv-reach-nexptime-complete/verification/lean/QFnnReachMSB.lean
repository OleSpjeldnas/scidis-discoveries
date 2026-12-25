import QFnnReachZero

/-!
# MSB-first BV literals (`reduceMSB`)

`Term.evMSB` reads a literal `c` MSB-first: word index `i` carries bit `l - 1 - i` of `c`.
Constants `≤ 3` address only the two trailing mantissa bits `m_{p-1}, m_p`, so every mask on
the sign, exponent, or leading mantissa positions comes from neuron outputs.
* `Y_k = 2^(2^k)` (`k ≤ E - 2`) are forced by a gadget whose literals are only `0` and `3`;
  `expTerm v` (an OR of `Y_k` words) is the word of `2^v`.
* `Ush = 2^2 (1 + Σ_{j ≤ p₀} 2^{-j})` (`p₀ = N + W`) is forced via `const 1` and the marker
  `X_{p₀} + J`; `Lt = ¬(Ush ⊕ Y_1)` masks everything except mantissa positions `1..p₀`.
* The tiling formula is `phi2F` with every `LOW` literal replaced by `Lt`. Truncating mantissas
  to `p₀` bits and halving exponents maps the instance onto the verified `p₀ = N + W` bridge
  (`phi2_iff_out`, `good_solvable`, `complete_good`).
-/

namespace QFnnReach

/-! ## MSB-first semantics -/

def Term.evMSB (l : Nat) (σ : Nat → Nat → Bool) (i : Nat) : Term → Bool
  | .var v => σ v i
  | .const c => c.testBit (l - 1 - i)
  | .not t => !(t.evMSB l σ i)
  | .and a b => a.evMSB l σ i && b.evMSB l σ i
  | .or a b => a.evMSB l σ i || b.evMSB l σ i

def Fml.holdsMSB (l : Nat) (σ : Nat → Nat → Bool) : Fml → Prop
  | .eq a b => ∀ i, i < l → a.evMSB l σ i = b.evMSB l σ i
  | .neg f => ¬ f.holdsMSB l σ
  | .conj f g => f.holdsMSB l σ ∧ g.holdsMSB l σ

def Fml.allConsts (q : Nat → Prop) (f : Fml) : Prop := ∀ c ∈ f.consts, q c

/-! ## One-layer ReLU neurons with weights in `{0,1,2,3}` and biases in `{0,...,5}` -/

inductive NeuronG
  | copy (u : Nat)
  | add (u v : Nat)
  | constB (b : Int)
  | scale (w : Int) (u : Nat)
  | addB (u : Nat) (b : Int)

def NeuronG.wt : NeuronG → Nat → Int
  | .copy u, j => if j = u then 1 else 0
  | .add u v, j => (if j = u then 1 else 0) + (if j = v then 1 else 0)
  | .constB _, _ => 0
  | .scale w u, j => if j = u then w else 0
  | .addB u _, j => if j = u then 1 else 0

def NeuronG.bias : NeuronG → Int
  | .constB b => b
  | .addB _ b => b
  | _ => 0

/-- Paper neuron: fold `acc +_F r(w_j) ·_F x_j` over `ord`, add `r(bias)`, apply `relu_F`. -/
def paperNeuronG {p Ea : Nat} (R : PaperArith p Ea) (ord : List Nat) (xs : Nat → FZ)
    (nr : NeuronG) : FZ :=
  reluF (R.addF (ord.foldl (fun acc j => R.addF acc (R.mulF (R.quant (nr.wt j)) (xs j))) .zero)
    (R.quant nr.bias))

structure InstMSB where
  p : Nat
  E : Nat
  d : Nat
  net : List NeuronG
  phi1 : Fml
  phi2 : Fml

def InstMSB.SatMSBSec2Ord (I : InstMSB) (R : PaperArith I.p (I.E - 1)) (ord : Nat → List Nat) :
    Prop :=
  ∃ xs : Nat → FZ,
    (∀ v, v < I.d → (xs v).wf I.p (I.E - 1)) ∧
    I.phi1.holdsMSB (1 + I.E + I.p) (fun v i => (xs v).word I.p I.E i) ∧
    I.phi2.holdsMSB (1 + I.E + I.p)
      (fun v i => (paperNeuronG R (ord v) xs (I.net.getD v (.constB 0))).word I.p I.E i)

/-! ## Words of bitwise combinations -/

def fA (x y : Flt) : Flt := ⟨x.s && y.s, x.e &&& y.e, x.k &&& y.k⟩
def fO (x y : Flt) : Flt := ⟨x.s || y.s, x.e ||| y.e, x.k ||| y.k⟩
def fX (x y : Flt) : Flt := ⟨x.s ^^ y.s, x.e ^^^ y.e, x.k ^^^ y.k⟩

section Words
variable {P E : Nat}

theorem bit_fA (x y : Flt) (i : Nat) : bit P E (fA x y) i = (bit P E x i && bit P E y i) := by
  unfold bit
  by_cases h0 : i = 0 <;> by_cases h1 : i ≤ E <;> by_cases h2 : i ≤ E + P <;>
    simp [h0, h1, h2, fA, Nat.testBit_and]

theorem bit_fO (x y : Flt) (i : Nat) : bit P E (fO x y) i = (bit P E x i || bit P E y i) := by
  unfold bit
  by_cases h0 : i = 0 <;> by_cases h1 : i ≤ E <;> by_cases h2 : i ≤ E + P <;>
    simp [h0, h1, h2, fO, Nat.testBit_or]

theorem bit_fX (x y : Flt) (i : Nat) : bit P E (fX x y) i = (bit P E x i ^^ bit P E y i) := by
  unfold bit
  by_cases h0 : i = 0 <;> by_cases h1 : i ≤ E <;> by_cases h2 : i ≤ E + P <;>
    simp [h0, h1, h2, fX, Nat.testBit_xor]

theorem bit_inj {x y : Flt} (hx : x.wf P E) (hy : y.wf P E)
    (h : ∀ i, i < 1 + E + P → bit P E x i = bit P E y i) : x = y := by
  have hs : x.s = y.s := by simpa [bit] using h 0 (by omega)
  have he : x.e = y.e := eq_of_bits_lt hx.1 hy.1 (fun t ht => by
    have := h (t + 1) (by omega)
    unfold bit at this
    rwa [ifN (by omega), ifP (by omega), ifN (by omega), ifP (by omega),
      show t + 1 - 1 = t by omega] at this)
  have hk : x.k = y.k := eq_of_bits_lt hx.2 hy.2 (fun t ht => by
    have := h (E + P - t) (by omega)
    unfold bit at this
    rwa [ifN (by omega), ifN (by omega), ifP (by omega), ifN (by omega), ifN (by omega),
      ifP (by omega), show E + P - (E + P - t) = t by omega] at this)
  cases x; cases y; simp_all

theorem fA_wf {x y : Flt} (hy : y.wf P E) : (fA x y).wf P E :=
  ⟨Nat.and_lt_two_pow _ hy.1, Nat.and_lt_two_pow _ hy.2⟩
theorem fO_wf {x y : Flt} (hx : x.wf P E) (hy : y.wf P E) : (fO x y).wf P E :=
  ⟨Nat.or_lt_two_pow hx.1 hy.1, Nat.or_lt_two_pow hx.2 hy.2⟩
theorem fX_wf {x y : Flt} (hx : x.wf P E) (hy : y.wf P E) : (fX x y).wf P E :=
  ⟨Nat.xor_lt_two_pow hx.1 hy.1, Nat.xor_lt_two_pow hx.2 hy.2⟩

/-- `t` evaluates (MSB-first, on words of length `1 + E + P`) to the word of `x`. -/
def Rep (P E : Nat) (σ : Nat → Nat → Bool) (t : Term) (x : Flt) : Prop :=
  ∀ i, i < 1 + E + P → t.evMSB (1 + E + P) σ i = bit P E x i

variable {σ : Nat → Nat → Bool} {a b : Term} {x y : Flt}

theorem rep_and (ha : Rep P E σ a x) (hb : Rep P E σ b y) : Rep P E σ (.and a b) (fA x y) :=
  fun i hi => by simp only [Term.evMSB, ha i hi, hb i hi, bit_fA]

theorem rep_or (ha : Rep P E σ a x) (hb : Rep P E σ b y) : Rep P E σ (.or a b) (fO x y) :=
  fun i hi => by simp only [Term.evMSB, ha i hi, hb i hi, bit_fO]

theorem rep_xor (ha : Rep P E σ a x) (hb : Rep P E σ b y) : Rep P E σ (Term.xor a b) (fX x y) :=
  fun i hi => by
    simp only [Term.xor, Term.evMSB, ha i hi, hb i hi, bit_fX]
    cases bit P E x i <;> cases bit P E y i <;> rfl

/-- MSB-first, a literal `c < 2^P` is the word of the float with mantissa field `c`. -/
theorem rep_const {c : Nat} (hc : c < 2 ^ P) : Rep P E σ (.const c) ⟨false, 0, c⟩ := by
  intro i hi
  simp only [Term.evMSB]
  unfold bit
  by_cases h0 : i = 0
  · rw [ifP h0]; exact testBit_ge hc (by omega)
  by_cases h1 : i ≤ E
  · rw [ifN h0, ifP h1, Nat.zero_testBit]; exact testBit_ge hc (by omega)
  · rw [ifN h0, ifN h1, ifP (by omega)]; congr 1; omega

theorem rep_out (out : Nat → FZ) (v : Nat) :
    Rep P E (fun v i => (out v).word P E i) (.var v) (out v).toFlt :=
  fun i _ => word_toFlt P E (out v) i

theorem eq_rep (ha : Rep P E σ a x) (hb : Rep P E σ b y) (hx : x.wf P E) (hy : y.wf P E) :
    (Fml.eq a b).holdsMSB (1 + E + P) σ ↔ x = y := by
  simp only [Fml.holdsMSB]
  constructor
  · intro h; exact bit_inj hx hy (fun i hi => by rw [← ha i hi, ← hb i hi]; exact h i hi)
  · rintro rfl i hi; rw [ha i hi, hb i hi]

end Words

/-! ## Exact evaluation of `paperNeuronG` -/

section NeuronExact
variable {p Ea : Nat} (R : PaperArith p Ea)

theorem quant_exact (c : Int) (z : FZ) (hz : z.wf p Ea) (h : z.num p = c * 2 ^ p) :
    R.quant c = z :=
  R.fix c 0 z hz (by rw [h]; simp)

theorem mulF_exact {a b c : FZ} (hc : c.wf p Ea) (h : c.num p * 2 ^ p = a.num p * b.num p) :
    R.mulF a b = c := by
  apply R.fix _ _ c hc
  simp only [dmul, FZ.dval]
  rw [Int.pow_add, ← h, Int.mul_assoc]

theorem neuronG_exact (L : List Nat) (hL : L.Nodup) (xs : Nat → FZ) (nr : NeuronG) (u v : Nat)
    (huv : u ≠ v) (hu : u ∈ L) (hv : v ∈ L) (hz : ∀ j, j ≠ u → j ≠ v → nr.wt j = 0)
    (A B C D : FZ) (hA : A.wf p Ea) (hB : B.wf p Ea) (hC : C.wf p Ea) (hD : D.wf p Ea)
    (eA : R.mulF (R.quant (nr.wt u)) (xs u) = A) (eB : R.mulF (R.quant (nr.wt v)) (xs v) = B)
    (eC : C.num p = A.num p + B.num p) (eD : D.num p = C.num p + (R.quant nr.bias).num p) :
    paperNeuronG R L xs nr = reluF D := by
  let g : Bool → Bool → FZ := fun a b => match a, b with
    | false, false => .zero
    | true, false => A
    | false, true => B
    | true, true => C
  have gwf : ∀ a b, (g a b).wf p Ea := by
    intro a b; cases a <;> cases b
    · trivial
    · exact hB
    · exact hA
    · exact hC
  let stp := fun acc j => R.addF acc (R.mulF (R.quant (nr.wt j)) (xs j))
  have key := fold_two stp g u v (by
    intro a b j ha hb
    by_cases hj : j = u
    · subst hj
      rw [ha rfl]
      show R.addF (g false b) (R.mulF (R.quant (nr.wt j)) (xs j)) = _
      rw [eA]
      cases b
      · simp only [g, decide_true, Bool.or_true, Bool.or_false, decide_eq_false huv]
        exact zero_addF R hA
      · simp only [g, decide_true, Bool.or_true, Bool.true_or]
        exact addF_exact R hC (by rw [eC, Int.add_comm])
    · by_cases hj' : j = v
      · subst hj'
        rw [hb rfl]
        show R.addF (g a false) (R.mulF (R.quant (nr.wt j)) (xs j)) = _
        rw [eB]
        cases a
        · simp only [g, decide_true, Bool.or_true, Bool.or_false, decide_eq_false hj]
          exact zero_addF R hB
        · simp only [g, decide_true, Bool.or_true, Bool.true_or]
          exact addF_exact R hC eC
      · show R.addF (g a b) (R.mulF (R.quant (nr.wt j)) (xs j)) = _
        rw [hz j hj hj', quant_zero, mulF_zero, addF_zero R (gwf a b)]
        simp [hj, hj']) L hL false false (by simp) (by simp)
  unfold paperNeuronG
  change reluF (R.addF (L.foldl stp (g false false)) (R.quant nr.bias)) = _
  rw [key]
  simp only [g, hu, hv, decide_true, Bool.or_true]
  rw [addF_exact R hD eD]

theorem quant_f (c : Nat) (x : Flt) (hx : x.wf p Ea) (hs : x.s = false) (h : val p x = c * 2 ^ p) :
    R.quant (c : Int) = .f x :=
  quant_exact R _ _ hx (by rw [num_pos hs, h]; push_cast; rfl)

def oth (u : Nat) : Nat := if u = 0 then 1 else 0

variable {d : Nat} {L : List Nat} (hL : L.Perm (List.range d)) (hd : 2 ≤ d) (xs : Nat → FZ)
include hL hd

theorem pn_one (u : Nat) (hu : u < d) (nr : NeuronG) (hz : ∀ j, j ≠ u → nr.wt j = 0) (A D : FZ)
    (hA : A.wf p Ea) (hD : D.wf p Ea) (eA : R.mulF (R.quant (nr.wt u)) (xs u) = A)
    (eD : D.num p = A.num p + (R.quant nr.bias).num p) : paperNeuronG R L xs nr = reluF D := by
  have ho : oth u ≠ u := by unfold oth; split <;> omega
  refine neuronG_exact R L (hL.nodup_iff.mpr List.nodup_range) xs nr u (oth u) (Ne.symm ho)
    (hL.mem_iff.mpr (List.mem_range.mpr hu))
    (hL.mem_iff.mpr (List.mem_range.mpr (by unfold oth; split <;> omega)))
    (fun j h _ => hz j h) A .zero A D hA trivial hA hD eA ?_ (by simp [FZ.num]) eD
  rw [hz _ ho, quant_zero, mulF_zero]

theorem pn_copy (u : Nat) (hu : u < d) (hw : (xs u).wf p Ea) :
    paperNeuronG R L xs (.copy u) = reluF (xs u) := by
  refine pn_one R hL hd xs u hu _ (fun j h => by simp [NeuronG.wt, h]) (xs u) (xs u) hw hw ?_
    (by simp [NeuronG.bias, quant_zero, FZ.num])
  rw [show (NeuronG.copy u).wt u = 1 by simp [NeuronG.wt], quant_one]
  apply mulF_exact R hw
  rw [num_pos (x := one) rfl]; simp [val, one, Int.mul_comm]

theorem pn_const (b : Nat) (q : Flt) (hqw : q.wf p Ea) (hqs : q.s = false)
    (hq : val p q = b * 2 ^ p) : paperNeuronG R L xs (.constB b) = .f q := by
  rw [pn_one R hL hd xs 0 (by omega) _ (fun _ _ => rfl) .zero (.f q) trivial hqw
    (by simp [NeuronG.wt, quant_zero, mulF_zero])
    (by simp only [NeuronG.bias, quant_f R b q hqw hqs hq, FZ.num, Int.zero_add])]
  exact relu_pos hqs

theorem pn_scale (w u : Nat) (hu : u < d) (y q z : Flt) (hy : xs u = .f y) (hys : y.s = false)
    (hqw : q.wf p Ea) (hqs : q.s = false) (hq : val p q = w * 2 ^ p) (hzw : z.wf p Ea)
    (hzs : z.s = false) (hv : val p z = w * val p y) :
    paperNeuronG R L xs (.scale w u) = .f z := by
  rw [pn_one R hL hd xs u hu _ (fun j h => by simp [NeuronG.wt, h]) (.f z) (.f z) hzw hzw ?_
    (by simp [NeuronG.bias, quant_zero, FZ.num])]
  · exact relu_pos hzs
  rw [show (NeuronG.scale w u).wt u = (w : Int) by simp [NeuronG.wt], quant_f R w q hqw hqs hq, hy]
  apply mulF_exact R (show (FZ.f z).wf p Ea from hzw)
  rw [num_pos hzs, num_pos hqs, num_pos hys, hq, hv]
  push_cast; grind

theorem pn_addB (b u : Nat) (hu : u < d) (y q z : Flt) (hy : xs u = .f y) (hys : y.s = false)
    (hyw : y.wf p Ea) (hqw : q.wf p Ea) (hqs : q.s = false) (hq : val p q = b * 2 ^ p)
    (hzw : z.wf p Ea) (hzs : z.s = false) (hv : val p z = val p y + b * 2 ^ p) :
    paperNeuronG R L xs (.addB u b) = .f z := by
  rw [pn_one R hL hd xs u hu _ (fun j h => by simp [NeuronG.wt, h]) (.f y) (.f z) hyw hzw
    (by rw [show (NeuronG.addB u b).wt u = 1 by simp [NeuronG.wt], quant_one, hy, mulF_one R hyw])
    (by rw [show (NeuronG.addB u b).bias = (b : Int) from rfl, quant_f R b q hqw hqs hq,
          num_pos hzs, num_pos hys, num_pos hqs, hv, hq]; simp)]
  exact relu_pos hzs

omit hd in
theorem pn_add (u v : Nat) (huv : u ≠ v) (hu : u < d) (hv : v < d) (y y' z : Flt)
    (hy : xs u = .f y) (hy' : xs v = .f y') (hys : y.s = false) (hys' : y'.s = false)
    (hyw : y.wf p Ea) (hyw' : y'.wf p Ea) (hzw : z.wf p Ea) (hzs : z.s = false)
    (hval : val p z = val p y + val p y') : paperNeuronG R L xs (.add u v) = .f z := by
  rw [neuronG_exact R L (hL.nodup_iff.mpr List.nodup_range) xs _ u v huv
    (hL.mem_iff.mpr (List.mem_range.mpr hu)) (hL.mem_iff.mpr (List.mem_range.mpr hv))
    (fun j h1 h2 => by simp [NeuronG.wt, h1, h2]) (.f y) (.f y') (.f z) (.f z) hyw hyw' hzw hzw
    (by rw [show (NeuronG.add u v).wt u = 1 by simp [NeuronG.wt, huv], quant_one, hy,
          mulF_one R hyw])
    (by rw [show (NeuronG.add u v).wt v = 1 by simp [NeuronG.wt, Ne.symm huv], quant_one, hy',
          mulF_one R hyw'])
    (by rw [num_pos hzs, num_pos hys, num_pos hys', hval]; simp)
    (by simp [NeuronG.bias, quant_zero, FZ.num])]
  exact relu_pos hzs

end NeuronExact

/-! ## Bit-level facts -/

theorem tb_top {m a : Nat} (ha : a < 2 ^ m) (i : Nat) :
    (2 ^ m + a).testBit i = (decide (i = m) || a.testBit i) := by
  rcases Nat.lt_trichotomy i m with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h]; simp [show i ≠ m by omega]
  · rw [Nat.testBit_two_pow_add_eq, testBit_ge ha (Nat.le_refl _)]; simp
  · have h2 : 2 ^ m + a < 2 ^ i := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show m + 1 ≤ i by omega)
      rw [Nat.pow_succ] at this; omega
    rw [testBit_ge h2 (Nat.le_refl _), testBit_ge ha (by omega)]; simp [show i ≠ m by omega]

theorem xor_top {m a b : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    (2 ^ m + a) ^^^ b = 2 ^ m + (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, tb_top ha, tb_top (Nat.xor_lt_two_pow ha hb), Nat.testBit_xor]
  by_cases h : i = m
  · subst h; simp [testBit_ge ha (Nat.le_refl _), testBit_ge hb (Nat.le_refl _)]
  · simp [h]

theorem pow_pow_xor {x y : Nat} (h : y < x) : (2 ^ x + 2 ^ y) ^^^ 2 ^ x = 2 ^ y := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, tb_top (Nat.pow_lt_pow_right (by decide) h)]
  simp only [Nat.testBit_two_pow]
  by_cases h1 : i = x <;> by_cases h2 : y = i <;> simp_all <;> omega

theorem tb_sub_pow {a b : Nat} (h : a ≤ b) (i : Nat) :
    (2 ^ b - 2 ^ a).testBit i = decide (a ≤ i ∧ i < b) := by
  have : 2 ^ b - 2 ^ a = (2 ^ (b - a) - 1) * 2 ^ a := by
    rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel h]
  rw [this, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h1 : a ≤ i <;> simp [h1] <;> omega

theorem xor_zero_eq {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun y => y.testBit i) h
  simp only [Nat.testBit_xor, Nat.zero_testBit] at this
  revert this; cases a.testBit i <;> cases b.testBit i <;> simp

theorem and3 (x : Nat) : x &&& 3 = x % 4 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 2; simpa using this

/-- The `U` gadget's bit equation `k ⊕ (2^(P-1) + k/2) = 2^q` has the unique solution
`k = 2^P - 2^(q+1)`. -/
theorem u_bits {P q k : Nat} (hk : k < 2 ^ P) (hq : q + 2 ≤ P)
    (h : k ^^^ (2 ^ (P - 1) + k / 2) = 2 ^ q) : k = 2 ^ P - 2 ^ (q + 1) := by
  have hk2 : k / 2 < 2 ^ (P - 1) := by
    have : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    omega
  have hb : ∀ i, (k.testBit i ^^ (decide (i = P - 1) || k.testBit (i + 1))) = decide (i = q) := by
    intro i
    have := congrArg (fun y => y.testBit i) h
    have e : (k / 2).testBit i = k.testBit (i + 1) := (Nat.testBit_succ k i).symm
    simp only [Nat.testBit_xor, tb_top hk2, Nat.testBit_two_pow, e] at this
    rw [this]; exact decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩
  apply Nat.eq_of_testBit_eq
  have key : ∀ t i, P - i = t → k.testBit i = decide (q < i ∧ i < P) := by
    intro t
    induction t with
    | zero => intro i hi; rw [testBit_ge hk (by omega)]; exact (decide_eq_false (by omega)).symm
    | succ t ih =>
      intro i hi
      have h1 := hb i
      by_cases hP : i = P - 1
      · rw [decide_eq_true hP, Bool.true_or, decide_eq_false (by omega : ¬ i = q)] at h1
        rw [decide_eq_true (by omega : q < i ∧ i < P)]
        revert h1; cases k.testBit i <;> simp
      · rw [decide_eq_false hP, Bool.false_or, ih (i + 1) (by omega)] at h1
        by_cases hiq : i = q
        · rw [decide_eq_true hiq, decide_eq_true (by omega : q < i + 1 ∧ i + 1 < P)] at h1
          rw [decide_eq_false (by omega : ¬ (q < i ∧ i < P))]
          revert h1; cases k.testBit i <;> simp
        · rw [decide_eq_false hiq] at h1
          rw [show decide (q < i ∧ i < P) = decide (q < i + 1 ∧ i + 1 < P) from
            decide_eq_decide.mpr (by omega)]
          revert h1; cases k.testBit i <;> cases decide (q < i + 1 ∧ i + 1 < P) <;> simp
  intro i; rw [key _ i rfl, tb_sub_pow (by omega)]; exact decide_eq_decide.mpr (by omega)

theorem holdsMSB_conj {l : Nat} {σ : Nat → Nat → Bool} {f g : Fml} :
    (Fml.conj f g).holdsMSB l σ ↔ f.holdsMSB l σ ∧ g.holdsMSB l σ := Iff.rfl

theorem rep_fz {P E : Nat} (out : Nat → FZ) (v : Nat) (x : Flt) (h : out v = .f x) :
    Rep P E (fun v i => (out v).word P E i) (.var v) x :=
  fun i _ => by simp only [Term.evMSB, h]; rfl

theorem relu_toFlt {z : FZ} {x : Flt} (h : (reluF z).toFlt = x) (hx : x ≠ ⟨false, 0, 0⟩) :
    z = .f x ∧ x.s = false := by
  cases z with
  | zero => exact absurd h.symm hx
  | f y =>
    unfold reluF at h
    cases hs : y.s
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, FZ.toFlt] at h; subst h; exact ⟨rfl, hs⟩
    · simp only [hs, ↓reduceIte, FZ.toFlt] at h; exact absurd h.symm hx

theorem relu_wf {P Ea E : Nat} {z : FZ} (hz : z.wf P Ea) (hE : 2 ^ Ea ≤ 2 ^ E) :
    (reluF z).toFlt.wf P E := by
  cases z with
  | zero => exact ⟨Nat.two_pow_pos E, Nat.two_pow_pos P⟩
  | f y =>
    cases hs : y.s
    · simp only [reluF, hs, Bool.false_eq_true, ↓reduceIte, FZ.toFlt]
      exact ⟨Nat.lt_of_lt_of_le hz.1 hE, hz.2⟩
    · simp only [reluF, hs, ↓reduceIte, FZ.toFlt]
      exact ⟨Nat.two_pow_pos E, Nat.two_pow_pos P⟩

/-! ## The network -/

def ofN : Neuron → NeuronG
  | .copy u => .copy u
  | .add u v => .add u v

/-- Layout: inputs `0 .. 7+3T+M-1` and outputs `0 .. nL-1` are those of `reduce`/`netL`; then
input `iU = 7+3T+M`, inputs `iY s` (`Y_{s+2}`) and `iZ s` (`Z_{s+1}`); outputs `nL .. nL+5` are
`Y_0 = 2`, `Y_1 = 4`, `3`, `M_1 = 5`, `copy U`, `Ush = U + 4`, then six outputs per basis step. -/
def nL (T M : Nat) : Nat := 7 + 3 * T + M + M + 3 + 2 * T
def iY (T M s : Nat) : Nat := 7 + 3 * T + M + 1 + 2 * s
def iZ (T M s : Nat) : Nat := 7 + 3 * T + M + 2 + 2 * s
def oB (T M s : Nat) : Nat := nL T M + 6 + 6 * s
def oYk (T M j : Nat) : Nat := if j = 0 then nL T M else if j = 1 then nL T M + 1 else oB T M (j - 2)
def oMk (T M j : Nat) : Nat := if j = 1 then nL T M + 3 else oB T M (j - 2) + 4

def stepN (T M s : Nat) : Nat → NeuronG
  | 0 => .copy (iY T M s)
  | 1 => .copy (iZ T M s)
  | 2 => .scale 2 (iY T M s)
  | 3 => .scale 3 (iY T M s)
  | 4 => .addB (iY T M s) 1
  | _ => if s = 0 then .addB (iZ T M 0) 4 else .add (iY T M (s - 1)) (iZ T M s)

def netG (T M v : Nat) : NeuronG :=
  if v < nL T M then ofN (netFn T M v)
  else if v = nL T M then .constB 2
  else if v = nL T M + 1 then .constB 4
  else if v = nL T M + 2 then .constB 3
  else if v = nL T M + 3 then .constB 5
  else if v = nL T M + 4 then .copy (7 + 3 * T + M)
  else if v = nL T M + 5 then .addB (7 + 3 * T + M) 4
  else stepN T M ((v - (nL T M + 6)) / 6) ((v - (nL T M + 6)) % 6)

theorem netG_oB (T M s r : Nat) (hr : r < 6) : netG T M (oB T M s + r) = stepN T M s r := by
  unfold netG oB
  rw [ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega),
    ifN (by omega), ifN (by omega),
    show (nL T M + 6 + 6 * s + r - (nL T M + 6)) / 6 = s by omega,
    show (nL T M + 6 + 6 * s + r - (nL T M + 6)) % 6 = r by omega]

theorem netG_nL (T M r : Nat) (hr : r < 6) : netG T M (nL T M + r) =
    [NeuronG.constB 2, .constB 4, .constB 3, .constB 5, .copy (7 + 3 * T + M),
      .addB (7 + 3 * T + M) 4].getD r (.constB 0) := by
  unfold netG
  rw [ifN (by omega)]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega) with h | h | h | h | h | h <;>
    subst h <;> simp

theorem netG_lt (T M v : Nat) (hv : v < nL T M) : netG T M v = ofN (netFn T M v) := by
  unfold netG; rw [ifP hv]

def outG {P Ea : Nat} (R : PaperArith P Ea) (ord : Nat → List Nat) (xs : Nat → FZ) (T M v : Nat) :
    FZ := paperNeuronG R (ord v) xs (netG T M v)

/-! ## The output specification -/

/-- Basis step `s`: from `Y_{s+1} = 2^d`, `M_{s+1} = 2^d + 1` (`d = 2^(s+1)`), force
`Y_{s+2} = 2^(2d)` and `Z_{s+1} = 1 + 2^{-d}`. -/
def stepFml (T M s : Nat) : Fml :=
  .conj (.neg (.eq (.var (oB T M s)) (.const 0)))
  (.conj (.eq (.and (.var (oB T M s)) (.or (.var (nL T M)) (.var (nL T M + 1)))) (.const 0))
  (.conj (.eq (.and (.var (oB T M s)) (.const 3)) (.const 0))
  (.conj (.eq (Term.xor (.var (oB T M s + 3)) (.var (oB T M s + 2)))
              (Term.xor (.var (nL T M + 2)) (.var (nL T M))))
  (.conj (.eq (.var (oB T M s + 1)) (Term.xor (.var (oMk T M (s + 1))) (.var (oYk T M (s + 1)))))
  (.eq (Term.xor (.var (oB T M s + 4)) (.var (oB T M s)))
       (Term.xor (.var (oB T M s + 5)) (.var (oMk T M (s + 1)))))))))

/-- `expT v j`: OR of the `Y_k` (`k < j`) selected by the bits of `v`; the word of `2^(v mod 2^j)`. -/
def expT (T M v : Nat) : Nat → Term
  | 0 => .const 0
  | j + 1 => .or (expT T M v j) (if v.testBit j then .var (oYk T M j) else .const 0)

/-- The mask: `1` everywhere except mantissa positions `1..p₀`. -/
def Lt (T M : Nat) : Term := .not (Term.xor (.var (nL T M + 5)) (.var (nL T M + 1)))

def pinFml (T M E : Nat) (ex : Nat → Nat) : Fml :=
  .conj (.eq (.var 0) (.var (nL T M)))
  (.conj (allRange M (fun i => .eq (.var (7 + 3 * T + i)) (expT T M (ex i + 1) (E - 1))))
  (.conj (.eq (.and (.var (nL T M + 4)) (expT T M (2 ^ (E - 1) - 1) (E - 1))) (.var (nL T M)))
  (.conj (.eq (.and (.var (nL T M + 4)) (.const 1)) (.const 0))
  (.conj (.eq (Term.xor (.var (nL T M + 4)) (.var (nL T M + 5)))
              (.or (Term.xor (.var (7 + 3 * T + M + 3)) (.var (7 + 3 * T + 3)))
                   (.or (.var (nL T M)) (.var (nL T M + 1)))))
  (allRange (6 + 3 * T) (fun u => .eq (.and (.var (u + 1)) (Lt T M)) (.var (nL T M))))))))

/-- Replace every non-zero literal by the term `L`. -/
def Term.trL (L : Term) : Term → Term
  | .var v => .var v
  | .const c => if c = 0 then .const 0 else L
  | .not t => .not (Term.trL L t)
  | .and a b => .and (Term.trL L a) (Term.trL L b)
  | .or a b => .or (Term.trL L a) (Term.trL L b)

def Fml.trL (L : Term) : Fml → Fml
  | .eq a b => .eq (Term.trL L a) (Term.trL L b)
  | .neg f => .neg (Fml.trL L f)
  | .conj f g => .conj (Fml.trL L f) (Fml.trL L g)

theorem holdsMSB_neg {l : Nat} {σ : Nat → Nat → Bool} {f : Fml} :
    (Fml.neg f).holdsMSB l σ ↔ ¬ f.holdsMSB l σ := Iff.rfl

/-! ## The exponent basis -/

theorem fwf {P E e k : Nat} (he : e < 2 ^ E) (hk : k < 2 ^ P) : Flt.wf P E ⟨false, e, k⟩ :=
  ⟨he, hk⟩

section Basis
variable {P E Ea : Nat} (R : PaperArith P Ea) (T M d : Nat) (ord : Nat → List Nat) (xs : Nat → FZ)

theorem outG_oB0 (s : Nat) : outG R ord xs T M (oB T M s) =
    paperNeuronG R (ord (oB T M s)) xs (.copy (iY T M s)) := by
  have := netG_oB T M s 0 (by omega); simp only [Nat.add_zero] at this
  unfold outG; rw [this]; rfl

theorem outG_oB (s r : Nat) (hr : r < 6) : outG R ord xs T M (oB T M s + r) =
    paperNeuronG R (ord (oB T M s + r)) xs (stepN T M s r) := by
  unfold outG; rw [netG_oB T M s r hr]

theorem step_iff (s : Nat) (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hdY : iY T M s < d) (hdZ : iZ T M s < d) (hdY' : iY T M (s - 1) < d)
    (hwY : (xs (iY T M s)).wf P Ea) (hwZ : (xs (iZ T M s)).wf P Ea)
    (hEa : E = Ea + 1) (hP2 : P + 2 = 2 ^ Ea) (h4Ea : 2 ^ Ea % 4 = 0) (hdP : 2 * 2 ^ (s + 1) ≤ P)
    (hc0 : outG R ord xs T M (nL T M) = .f ⟨false, 1, 0⟩)
    (hc1 : outG R ord xs T M (nL T M + 1) = .f ⟨false, 2, 0⟩)
    (hc2 : outG R ord xs T M (nL T M + 2) = .f ⟨false, 1, 2 ^ (P - 1)⟩)
    (hY : outG R ord xs T M (oYk T M (s + 1)) = .f ⟨false, 2 ^ (s + 1), 0⟩)
    (hM : outG R ord xs T M (oMk T M (s + 1)) = .f ⟨false, 2 ^ (s + 1), 2 ^ (P - 2 ^ (s + 1))⟩)
    (hYin : 0 < s → xs (iY T M (s - 1)) = .f ⟨false, 2 ^ (s + 1), 0⟩) :
    (stepFml T M s).holdsMSB (1 + E + P) (fun v i => (outG R ord xs T M v).word P E i) ↔
      xs (iY T M s) = .f ⟨false, 2 * 2 ^ (s + 1), 0⟩ ∧
        xs (iZ T M s) = .f ⟨false, 0, 2 ^ (P - 2 ^ (s + 1))⟩ := by
  have hD2 : 2 ≤ 2 ^ (s + 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ s + 1 by omega); simpa using this
  have hDe : 2 ^ (s + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
  have hs0D : s = 0 → 2 ^ (s + 1) = 2 := by intro h; subst h; rfl
  have hBD : 2 ^ (2 ^ (s + 1)) * 2 ^ (P - 2 * 2 ^ (s + 1)) = 2 ^ (P - 2 ^ (s + 1)) := by
    rw [← Nat.pow_add]; congr 1; omega
  generalize 2 ^ (s + 1) = D at *
  have hEE : 2 ^ E = 2 * 2 ^ Ea := by rw [hEa, Nat.pow_succ]; omega
  have hP1 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hP4 : 2 ^ P = 4 * 2 ^ (P - 2) := by
    rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
  have hAD : 2 ^ D * 2 ^ (P - D) = 2 ^ P := by rw [← Nat.pow_add]; congr 1; omega
  have hEle : 2 ^ Ea ≤ 2 ^ E := by omega
  have hPA : 2 ^ (P - D) < 2 ^ P := Nat.pow_lt_pow_right (by decide) (by omega)
  have hPB : 2 ^ (P - 2 * D) < 2 ^ (P - D) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hA2 : 2 ^ (P - D) * 2 ≤ 2 ^ P := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hL : ∀ v, (ord v).Perm (List.range d) := hord
  -- the outputs of step `s`
  have o0 : outG R ord xs T M (oB T M s) = reluF (xs (iY T M s)) := by
    rw [outG_oB0]; exact pn_copy R (hL _) hd2 xs _ hdY hwY
  have o1 : outG R ord xs T M (oB T M s + 1) = reluF (xs (iZ T M s)) := by
    rw [outG_oB _ _ _ _ _ _ _ (by omega)]; exact pn_copy R (hL _) hd2 xs _ hdZ hwZ
  have o2 : ∀ y : Flt, xs (iY T M s) = .f y → y.s = false → y.wf P Ea → y.e + 1 < 2 ^ Ea →
      outG R ord xs T M (oB T M s + 2) = .f ⟨false, y.e + 1, y.k⟩ := by
    intro y hy hys hyw he
    rw [outG_oB _ _ _ _ _ _ _ (by omega)]
    exact pn_scale R (hL _) hd2 xs 2 _ hdY y ⟨false, 1, 0⟩ _ hy hys (fwf (by omega) (by omega)) rfl
      (by simp [val] <;> omega) (fwf he hyw.2) rfl (by simp only [val, Nat.pow_succ]; grind)
  have o3a : ∀ y : Flt, xs (iY T M s) = .f y → y.s = false → y.wf P Ea → y.e + 1 < 2 ^ Ea →
      y.k % 4 = 0 → 3 * y.k < 2 ^ P →
      outG R ord xs T M (oB T M s + 3) = .f ⟨false, y.e + 1, 2 ^ (P - 1) + 3 * y.k / 2⟩ := by
    intro y hy hys hyw he hk4 hk3
    rw [outG_oB _ _ _ _ _ _ _ (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, y.k = 2 * j := ⟨y.k / 2, by omega⟩
    exact pn_scale R (hL _) hd2 xs 3 _ hdY y ⟨false, 1, 2 ^ (P - 1)⟩ _ hy hys
      (fwf (by omega) (by omega)) rfl (by simp only [val] <;> omega) (fwf he (by omega)) rfl
      (by simp only [val, Nat.pow_succ]; rw [hj, show 3 * (2 * j) / 2 = 3 * j by omega, hP1]; grind)
  have o3b : ∀ y : Flt, xs (iY T M s) = .f y → y.s = false → y.wf P Ea → y.e + 2 < 2 ^ Ea →
      y.k % 4 = 0 → ¬ 3 * y.k < 2 ^ P →
      outG R ord xs T M (oB T M s + 3) = .f ⟨false, y.e + 2, (3 * y.k - 2 ^ P) / 4⟩ := by
    intro y hy hys hyw he hk4 hk3
    rw [outG_oB _ _ _ _ _ _ _ (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, y.k = 4 * j := ⟨y.k / 4, by omega⟩
    have hkw := hyw.2
    exact pn_scale R (hL _) hd2 xs 3 _ hdY y ⟨false, 1, 2 ^ (P - 1)⟩ _ hy hys
      (fwf (by omega) (by omega)) rfl (by simp only [val] <;> omega) (fwf he (by omega)) rfl
      (by
        simp only [val, Nat.pow_add]
        rw [hj, hP4, show (3 * (4 * j) - 4 * 2 ^ (P - 2)) / 4 = 3 * j - 2 ^ (P - 2) by omega,
          show 4 * 2 ^ (P - 2) + (3 * j - 2 ^ (P - 2)) = 3 * 2 ^ (P - 2) + 3 * j by omega]
        grind)
  have o4 : ∀ e, xs (iY T M s) = .f ⟨false, e, 0⟩ → 1 ≤ e → e ≤ P →
      outG R ord xs T M (oB T M s + 4) = .f ⟨false, e, 2 ^ (P - e)⟩ := by
    intro e hy he1 heP
    rw [outG_oB _ _ _ _ _ _ _ (by omega)]
    have hy' := hwY; rw [hy] at hy'
    have hEP : 2 ^ e * 2 ^ (P - e) = 2 ^ P := by rw [← Nat.pow_add]; congr 1; omega
    have hPe : 2 ^ (P - e) < 2 ^ P := Nat.pow_lt_pow_right (by decide) (by omega)
    exact pn_addB R (hL _) hd2 xs 1 _ hdY _ one _ hy rfl hy' ⟨Nat.two_pow_pos Ea, Nat.two_pow_pos P⟩
      rfl (by simp [val, one]) ⟨hy'.1, hPe⟩ rfl (by simp only [val]; grind)
  have o5 : xs (iZ T M s) = .f ⟨false, 0, 2 ^ (P - D)⟩ →
      outG R ord xs T M (oB T M s + 5) = .f ⟨false, D, 2 ^ (P - D) + 2 ^ (P - 2 * D)⟩ := by
    intro hz
    have hz' := hwZ; rw [hz] at hz'
    have hzw : Flt.wf P Ea ⟨false, D, 2 ^ (P - D) + 2 ^ (P - 2 * D)⟩ :=
      fwf (by omega) (by omega)
    rw [outG_oB _ _ _ _ _ _ _ (by omega)]
    by_cases hs : s = 0
    · subst hs
      have hD : D = 2 := hs0D rfl
      subst hD
      exact pn_addB R (hL _) hd2 xs 4 _ hdZ _ ⟨false, 2, 0⟩ _ hz rfl hz' (fwf (by omega) (by omega)) rfl
        (by simp [val] <;> omega) hzw rfl (by simp only [val]; grind)
    · have hy := hYin (by omega)
      have hy' : Flt.wf P Ea ⟨false, D, 0⟩ := (fwf (by omega) (Nat.two_pow_pos P))
      show paperNeuronG R _ xs (if s = 0 then _ else _) = _
      rw [ifN hs]
      exact pn_add R (hL _) xs _ _ (by unfold iY iZ; omega) hdY' hdZ _ _ _ hy hz rfl rfl hy' hz'
        hzw rfl (by simp only [val]; grind)
  -- the atoms
  have w00 : Flt.wf P E ⟨false, 0, 0⟩ := ⟨Nat.two_pow_pos E, Nat.two_pow_pos P⟩
  have wY : (reluF (xs (iY T M s))).toFlt.wf P E := relu_wf hwY hEle
  have wZ : (reluF (xs (iZ T M s))).toFlt.wf P E := relu_wf hwZ hEle
  have wM : Flt.wf P E ⟨false, D, 2 ^ (P - D)⟩ := (fwf (by omega) hPA)
  have wYk : Flt.wf P E ⟨false, D, 0⟩ := (fwf (by omega) (Nat.two_pow_pos P))
  have wC : Flt.wf P E (fX ⟨false, 1, 2 ^ (P - 1)⟩ ⟨false, 1, 0⟩) :=
    fX_wf (fwf (by omega) (by omega)) (fwf (by omega) (by omega))
  have r0 := rep_out (P := P) (E := E) (outG R ord xs T M) (oB T M s)
  rw [o0] at r0
  have r1 := rep_out (P := P) (E := E) (outG R ord xs T M) (oB T M s + 1)
  rw [o1] at r1
  have rc0 := rep_fz (P := P) (E := E) _ _ _ hc0
  have rc1 := rep_fz (P := P) (E := E) _ _ _ hc1
  have rc2 := rep_fz (P := P) (E := E) _ _ _ hc2
  have rY := rep_fz (P := P) (E := E) _ _ _ hY
  have rM := rep_fz (P := P) (E := E) _ _ _ hM
  have rz : Rep P E (fun v i => (outG R ord xs T M v).word P E i) (.const 0) ⟨false, 0, 0⟩ :=
    rep_const (Nat.two_pow_pos P)
  have r3 : Rep P E (fun v i => (outG R ord xs T M v).word P E i) (.const 3) ⟨false, 0, 3⟩ :=
    rep_const (by omega)
  simp only [stepFml, holdsMSB_conj, holdsMSB_neg]
  rw [eq_rep r0 rz wY w00, eq_rep (rep_and r0 (rep_or rc0 rc1)) rz (fA_wf (fO_wf
    (fwf (by omega) (by omega)) (fwf (by omega) (by omega)))) w00, eq_rep (rep_and r0 r3) rz
    (fA_wf (fwf (by omega) (by omega))) w00, eq_rep r1 (rep_xor rM rY) wZ (fX_wf wM wYk)]
  have hZ0 : (⟨false, 0, 2 ^ (P - D)⟩ : Flt) ≠ ⟨false, 0, 0⟩ :=
    fun h => Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos (P - D)) (congrArg Flt.k h)
  have hfX : fX ⟨false, D, 2 ^ (P - D)⟩ ⟨false, D, 0⟩ = ⟨false, 0, 2 ^ (P - D)⟩ := by
    simp [fX]
  rw [hfX]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨hYf, hys⟩ := relu_toFlt rfl h1
    generalize (reluF (xs (iY T M s))).toFlt = y at *
    have he4 : y.e % 4 = 0 := by rw [← and3]; simpa [fA, fO] using congrArg Flt.e h2
    have hk4 : y.k % 4 = 0 := by rw [← and3]; simpa [fA] using congrArg Flt.k h3
    have hyw : y.wf P Ea := by have := hwY; rw [hYf] at this; exact this
    have heEa := hyw.1
    have hkP := hyw.2
    have hle : y.e + 4 ≤ P + 2 := by omega
    have hk0 : y.k = 0 := by
      have r2 := rep_fz (P := P) (E := E) _ _ _ (o2 y hYf hys hyw (by omega))
      by_cases hk3 : 3 * y.k < 2 ^ P
      · have r3' := rep_fz (P := P) (E := E) _ _ _ (o3a y hYf hys hyw (by omega) hk4 hk3)
        rw [eq_rep (rep_xor r3' r2) (rep_xor rc2 rc0) (fX_wf (fwf (by omega) (by omega))
          (fwf (by omega) hyw.2)) wC] at h4
        have := congrArg Flt.k h4
        simp only [fX, Nat.xor_zero] at this
        rw [xor_top (by omega) (by omega)] at this
        have := xor_zero_eq (show 3 * y.k / 2 ^^^ y.k = 0 by omega)
        omega
      · exfalso
        have r3' := rep_fz (P := P) (E := E) _ _ _ (o3b y hYf hys hyw (by omega) hk4 hk3)
        rw [eq_rep (rep_xor r3' r2) (rep_xor rc2 rc0) (fX_wf (fwf (by omega) (by omega))
          (fwf (by omega) hyw.2)) wC] at h4
        have := congrArg Flt.e h4
        simp only [fX, Nat.xor_self] at this
        have := xor_zero_eq this
        omega
    have he1 : 1 ≤ y.e := by
      apply Nat.pos_of_ne_zero; intro h0; apply h1
      rw [show y = ⟨y.s, y.e, y.k⟩ from rfl, hys, hk0, h0]
    have hYf' : xs (iY T M s) = .f ⟨false, y.e, 0⟩ := by
      rw [hYf, show y = ⟨y.s, y.e, y.k⟩ from rfl, hys, hk0]
    obtain ⟨hZf, _⟩ := relu_toFlt h5 hZ0
    have r4 := rep_fz (P := P) (E := E) _ _ _ (o4 y.e hYf' he1 (by omega))
    have r5 := rep_fz (P := P) (E := E) _ _ _ (o5 hZf)
    rw [eq_rep (rep_xor r4 r0) (rep_xor r5 rM) (fX_wf (fwf (by omega)
      (Nat.pow_lt_pow_right (by decide) (by omega))) (show Flt.wf P E y from ⟨by omega, hkP⟩))
      (fX_wf (fwf (by omega) (by omega)) wM)] at h6
    have := congrArg Flt.k h6
    simp only [fX, hk0, Nat.xor_zero] at this
    rw [pow_pow_xor (by omega)] at this
    have := congrArg (fun x => x.testBit (P - y.e)) this
    simp only [Nat.testBit_two_pow, decide_true] at this
    have := of_decide_eq_true this.symm
    refine ⟨?_, hZf⟩
    rw [hYf', show y.e = 2 * D by omega]
  · rintro ⟨hYv, hZv⟩
    have hy : (reluF (xs (iY T M s))).toFlt = ⟨false, 2 * D, 0⟩ := by rw [hYv]; rfl
    have hyw : Flt.wf P Ea ⟨false, 2 * D, 0⟩ := (fwf (by omega) (Nat.two_pow_pos P))
    rw [hy] at r0 ⊢
    refine ⟨fun h => by have := congrArg Flt.e h; simp at this; omega, ?_, ?_, ?_, ?_, ?_⟩
    · have := and3 (2 * D); simp [fA, fO, this]; omega
    · simp [fA]
    · have r2 := rep_fz (P := P) (E := E) _ _ _
        (o2 _ hYv rfl hyw (show 2 * D + 1 < 2 ^ Ea by omega))
      have r3' := rep_fz (P := P) (E := E) _ _ _
        (o3a _ hYv rfl hyw (show 2 * D + 1 < 2 ^ Ea by omega) (by simp)
          (by simp; exact Nat.two_pow_pos P))
      rw [eq_rep (rep_xor r3' r2) (rep_xor rc2 rc0) (fX_wf (fwf (show 2 * D + 1 < 2 ^ E by omega)
        (by simp <;> omega)) (fwf (show 2 * D + 1 < 2 ^ E by omega) (Nat.two_pow_pos P))) wC]
      simp [fX]
    · rw [hZv]; rfl
    · have r4 := rep_fz (P := P) (E := E) _ _ _ (o4 (2 * D) hYv (by omega) (by omega))
      have r5 := rep_fz (P := P) (E := E) _ _ _ (o5 hZv)
      rw [eq_rep (rep_xor r4 r0) (rep_xor r5 rM) (fX_wf (fwf (by omega)
        (Nat.pow_lt_pow_right (by decide) (by omega))) (fwf (by omega) (Nat.two_pow_pos P)))
        (fX_wf (fwf (by omega) (by omega)) wM)]
      simp only [fX, Nat.xor_self, Nat.xor_zero, Bool.xor_self]
      rw [pow_pow_xor (by omega)]

theorem outG_nL (r : Nat) (hr : r < 6) : outG R ord xs T M (nL T M + r) =
    paperNeuronG R (ord (nL T M + r)) xs ([NeuronG.constB 2, .constB 4, .constB 3, .constB 5,
      .copy (7 + 3 * T + M), .addB (7 + 3 * T + M) 4].getD r (.constB 0)) := by
  unfold outG; rw [netG_nL T M r hr]

theorem consts_val (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hP2 : P + 2 = 2 ^ Ea) (hP : 2 ≤ P) :
    outG R ord xs T M (nL T M) = .f ⟨false, 1, 0⟩ ∧
    outG R ord xs T M (nL T M + 1) = .f ⟨false, 2, 0⟩ ∧
    outG R ord xs T M (nL T M + 2) = .f ⟨false, 1, 2 ^ (P - 1)⟩ ∧
    outG R ord xs T M (nL T M + 3) = .f ⟨false, 2, 2 ^ (P - 2)⟩ := by
  have hP1 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hP4 : 2 ^ P = 4 * 2 ^ (P - 2) := by
    rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
  have h0 := outG_nL R T M ord xs 0 (by omega); simp only [Nat.add_zero] at h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; exact pn_const R (hord _) hd2 xs 2 _ (fwf (by omega) (Nat.two_pow_pos P)) rfl
      (by simp [val])
  · rw [outG_nL R T M ord xs 1 (by omega)]
    exact pn_const R (hord _) hd2 xs 4 _ (fwf (by omega) (Nat.two_pow_pos P)) rfl
      (by simp [val] <;> omega)
  · rw [outG_nL R T M ord xs 2 (by omega)]
    exact pn_const R (hord _) hd2 xs 3 ⟨false, 1, 2 ^ (P - 1)⟩
      (fwf (by omega) (Nat.pow_lt_pow_right (by decide) (by omega))) rfl
      (by simp only [val]; omega)
  · rw [outG_nL R T M ord xs 3 (by omega)]
    exact pn_const R (hord _) hd2 xs 5 ⟨false, 2, 2 ^ (P - 2)⟩
      (fwf (by omega) (Nat.pow_lt_pow_right (by decide) (by omega))) rfl
      (by simp only [val]; omega)

theorem out_copyY (s e : Nat) (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hdY : iY T M s < d) (hy : xs (iY T M s) = .f ⟨false, e, 0⟩) (hwY : (xs (iY T M s)).wf P Ea) :
    outG R ord xs T M (oB T M s) = .f ⟨false, e, 0⟩ := by
  rw [outG_oB0, pn_copy R (hord _) hd2 xs _ hdY hwY, hy]; rfl

theorem out_PY (s e : Nat) (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hdY : iY T M s < d) (hy : xs (iY T M s) = .f ⟨false, e, 0⟩) (hwY : (xs (iY T M s)).wf P Ea)
    (he1 : 1 ≤ e) (heP : e ≤ P) :
    outG R ord xs T M (oB T M s + 4) = .f ⟨false, e, 2 ^ (P - e)⟩ := by
  rw [outG_oB _ _ _ _ _ _ _ (by omega)]
  have hy' := hwY; rw [hy] at hy'
  have hEP : 2 ^ e * 2 ^ (P - e) = 2 ^ P := by rw [← Nat.pow_add]; congr 1; omega
  have hPe : 2 ^ (P - e) < 2 ^ P := Nat.pow_lt_pow_right (by decide) (by omega)
  exact pn_addB R (hord _) hd2 xs 1 _ hdY _ one _ hy rfl hy' ⟨Nat.two_pow_pos Ea, Nat.two_pow_pos P⟩
    rfl (by simp [val, one]) ⟨hy'.1, hPe⟩ rfl (by simp only [val]; grind)

theorem holdsMSB_all {l : Nat} {σ : Nat → Nat → Bool} :
    ∀ fs : List Fml, (Fml.all fs).holdsMSB l σ ↔ ∀ f ∈ fs, f.holdsMSB l σ
  | [] => by
    simp only [Fml.all, List.not_mem_nil]
    exact ⟨fun _ _ h => h.elim, fun _ _ _ => rfl⟩
  | f :: fs => by simp [Fml.all, holdsMSB_conj, holdsMSB_all fs]

theorem holdsMSB_allRange {l : Nat} {σ : Nat → Nat → Bool} {n : Nat} {f : Nat → Fml} :
    (allRange n f).holdsMSB l σ ↔ ∀ i, i < n → (f i).holdsMSB l σ := by
  simp [allRange, holdsMSB_all]

/-- The basis gadget holds iff every guessed basis input has its intended value. -/
theorem basis_iff (K : Nat) (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hdd : 7 + 3 * T + M + 1 + 2 * K ≤ d) (hwf : ∀ v, v < d → (xs v).wf P Ea)
    (hEa : E = Ea + 1) (hP2 : P + 2 = 2 ^ Ea) (h4Ea : 2 ^ Ea % 4 = 0) (hKP : 2 * 2 ^ K ≤ P)
    (hP : 2 ≤ P) :
    ((allRange K (stepFml T M)).holdsMSB (1 + E + P) (fun v i => (outG R ord xs T M v).word P E i)
      ↔ ∀ s, s < K → xs (iY T M s) = .f ⟨false, 2 * 2 ^ (s + 1), 0⟩ ∧
        xs (iZ T M s) = .f ⟨false, 0, 2 ^ (P - 2 ^ (s + 1))⟩) ∧
    ((∀ s, s < K → xs (iY T M s) = .f ⟨false, 2 * 2 ^ (s + 1), 0⟩) →
      ∀ j, j ≤ K + 1 → outG R ord xs T M (oYk T M j) = .f ⟨false, 2 ^ j, 0⟩) := by
  obtain ⟨c0, c1, c2, c3⟩ := consts_val R T M d ord xs hd2 hord hP2 hP
  have hpowK : ∀ s, s ≤ K → 2 ^ s ≤ 2 ^ K := fun s hs => Nat.pow_le_pow_right (by decide) hs
  have hIH : ∀ s, s ≤ K → (∀ s', s' < s → xs (iY T M s') = .f ⟨false, 2 * 2 ^ (s' + 1), 0⟩) →
      outG R ord xs T M (oYk T M (s + 1)) = .f ⟨false, 2 ^ (s + 1), 0⟩ ∧
      outG R ord xs T M (oMk T M (s + 1)) = .f ⟨false, 2 ^ (s + 1), 2 ^ (P - 2 ^ (s + 1))⟩ ∧
      (0 < s → xs (iY T M (s - 1)) = .f ⟨false, 2 ^ (s + 1), 0⟩) := by
    intro s hs hc
    cases s with
    | zero => exact ⟨by simp [oYk, c1], by simp [oMk, c3], fun h => absurd h (by omega)⟩
    | succ s =>
      have hy := hc s (by omega)
      rw [show 2 * 2 ^ (s + 1) = 2 ^ (s + 1 + 1) by rw [Nat.pow_succ]; omega] at hy
      have hle := hpowK (s + 1) hs
      have hpos := Nat.two_pow_pos (s + 1)
      have hdY : iY T M s < d := by unfold iY; omega
      refine ⟨?_, ?_, fun _ => hy⟩
      · simp only [oYk, show s + 1 + 1 ≠ 0 by omega, show s + 1 + 1 ≠ 1 by omega, ↓reduceIte,
          show s + 1 + 1 - 2 = s by omega]
        exact out_copyY R T M d ord xs s _ hd2 hord hdY hy (hwf _ hdY)
      · simp only [oMk, show s + 1 + 1 ≠ 1 by omega, ↓reduceIte, show s + 1 + 1 - 2 = s by omega]
        exact out_PY R T M d ord xs s _ hd2 hord hdY hy (hwf _ hdY) (by rw [Nat.pow_succ]; omega)
          (by rw [Nat.pow_succ]; omega)
  have hstep : ∀ s, s < K → (∀ s', s' < s → xs (iY T M s') = .f ⟨false, 2 * 2 ^ (s' + 1), 0⟩) →
      ((stepFml T M s).holdsMSB (1 + E + P) (fun v i => (outG R ord xs T M v).word P E i) ↔
        xs (iY T M s) = .f ⟨false, 2 * 2 ^ (s + 1), 0⟩ ∧
          xs (iZ T M s) = .f ⟨false, 0, 2 ^ (P - 2 ^ (s + 1))⟩) := by
    intro s hs hc
    obtain ⟨hY, hM, hYin⟩ := hIH s (by omega) hc
    have hdY : iY T M s < d := by unfold iY; omega
    have hdZ : iZ T M s < d := by unfold iZ; omega
    exact step_iff R T M d ord xs s hd2 hord hdY hdZ (by unfold iY; omega) (hwf _ hdY) (hwf _ hdZ)
      hEa hP2 h4Ea (by have := hpowK (s + 1) (by omega); rw [Nat.pow_succ] at this ⊢; omega)
      c0 c1 c2 hY hM hYin
  refine ⟨?_, ?_⟩
  · rw [holdsMSB_allRange]
    constructor
    · intro h
      have key : ∀ t, t ≤ K → ∀ s, s < t → xs (iY T M s) = .f ⟨false, 2 * 2 ^ (s + 1), 0⟩ ∧
          xs (iZ T M s) = .f ⟨false, 0, 2 ^ (P - 2 ^ (s + 1))⟩ := by
        intro t
        induction t with
        | zero => intro _ s hs; omega
        | succ t ih =>
          intro ht s hs
          by_cases hst : s < t
          · exact ih (by omega) s hst
          · have : s = t := by omega
            subst this
            exact (hstep s (by omega) (fun s' h' => (ih (by omega) s' h').1)).mp (h s (by omega))
      exact key K (Nat.le_refl K)
    · intro hc s hs
      exact (hstep s hs (fun s' _ => (hc s' (by omega)).1)).mpr (hc s hs)
  · intro hc j hj
    cases j with
    | zero => simp [oYk, c0]
    | succ s => exact (hIH s (by omega) (fun s' _ => hc s' (by omega))).1

end Basis

/-! ## `expT` -/

theorem mod_two_pow_succ (v j : Nat) :
    v % 2 ^ (j + 1) = v % 2 ^ j ||| (if v.testBit j then 2 ^ j else 0) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow]
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · split <;> simp [h, show i < j + 1 by omega, show j ≠ i by omega]
  · cases v.testBit i <;> simp
  · split <;> simp [show ¬ i < j by omega, show ¬ i < j + 1 by omega, show j ≠ i by omega]

theorem rep_expT {P E : Nat} (out : Nat → FZ) (T M v J : Nat)
    (hY : ∀ j, j < J → out (oYk T M j) = .f ⟨false, 2 ^ j, 0⟩) :
    ∀ j, j ≤ J → Rep P E (fun v i => (out v).word P E i) (expT T M v j) ⟨false, v % 2 ^ j, 0⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    have h := rep_const (P := P) (E := E) (σ := fun v i => (out v).word P E i) (c := 0)
      (Nat.two_pow_pos P)
    rw [show v % 2 ^ 0 = 0 by rw [Nat.pow_zero, Nat.mod_one]]; exact h
  | succ j ihj =>
    intro hj
    have ih := ihj (by omega)
    rw [expT]
    have h2 : Rep P E (fun v i => (out v).word P E i)
        (if v.testBit j then .var (oYk T M j) else .const 0)
        ⟨false, if v.testBit j then 2 ^ j else 0, 0⟩ := by
      cases hb : v.testBit j
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact rep_const (Nat.two_pow_pos P)
      · simp only [↓reduceIte]; exact rep_fz out _ _ (hY j (by omega))
    have h3 := rep_or ih h2
    have e : fO ⟨false, v % 2 ^ j, 0⟩ ⟨false, if v.testBit j then 2 ^ j else 0, 0⟩ =
        ⟨false, v % 2 ^ (j + 1), 0⟩ := by simp [fO, mod_two_pow_succ]
    rw [e] at h3; exact h3

/-! ## `phi2F` through `trL`: only mantissa positions `1..p₀` are compared -/

theorem LOW_ne_zero (E : Nat) : LOW E ≠ 0 := by
  have : 2 ≤ 2 ^ (E + 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ E + 1 by omega); simpa using this
  unfold LOW; omega

theorem trL_term {Bv E l : Nat} {σ σ0 : Nat → Nat → Bool} {L : Term} {i : Nat}
    (hi1 : E < i) (hL : L.evMSB l σ i = false) (hσ : ∀ v, σ v i = σ0 v i) :
    ∀ t : Term, t.ok Bv (E + 1) → (Term.trL L t).evMSB l σ i = t.ev σ0 i
  | .var v, _ => hσ v
  | .const c, h => by
    simp only [Term.trL, Term.ev]
    rw [testBit_ge (show c < 2 ^ (E + 1) from h) (by omega)]
    split
    · simp [Term.evMSB]
    · exact hL
  | .not t, h => by simp only [Term.trL, Term.evMSB, Term.ev, trL_term hi1 hL hσ t h]
  | .and a b, h => by
    simp only [Term.trL, Term.evMSB, Term.ev, trL_term hi1 hL hσ a h.1, trL_term hi1 hL hσ b h.2]
  | .or a b, h => by
    simp only [Term.trL, Term.evMSB, Term.ev, trL_term hi1 hL hσ a h.1, trL_term hi1 hL hσ b h.2]

def TrOK (E p0 Bv : Nat) (f : Fml) : Prop :=
  ∀ (l : Nat) (σ σ0 : Nat → Nat → Bool) (L : Term), E + p0 < l →
    (∀ i, i < l → L.evMSB l σ i = !decide (E < i ∧ i ≤ E + p0)) →
    (∀ v i, E < i → i ≤ E + p0 → σ v i = σ0 v i) → f.ok Bv (E + 1) →
    ((Fml.trL L f).holdsMSB l σ ↔ f.holds (1 + E + p0) σ0)

theorem trok_eqM (E p0 Bv : Nat) (a b : Term) : TrOK E p0 Bv (eqM E a b) := by
  intro l σ σ0 L hl hL hσ hok
  obtain ⟨⟨ha, _⟩, ⟨hb, _⟩⟩ := hok
  have hc : ∀ t, Term.trL L (.or t (.const (LOW E))) = .or (Term.trL L t) L := by
    intro t; simp [Term.trL, LOW_ne_zero]
  unfold eqM
  simp only [Fml.trL, hc, Fml.holdsMSB, Fml.holds, Term.evMSB, Term.ev, testBit_LOW]
  have key : ∀ i, E < i → i ≤ E + p0 → L.evMSB l σ i = false ∧
      ∀ t : Term, t.ok Bv (E + 1) → (Term.trL L t).evMSB l σ i = t.ev σ0 i := by
    intro i h1 h2
    have hLf : L.evMSB l σ i = false := by rw [hL i (by omega)]; simp [h1, h2]
    exact ⟨hLf, trL_term h1 hLf (fun v => hσ v i h1 h2)⟩
  constructor
  · intro h i hi
    by_cases hiE : i < E + 1
    · simp [hiE]
    · obtain ⟨hLf, ht⟩ := key i (by omega) (by omega)
      have := h i (by omega)
      rw [hLf, Bool.or_false, Bool.or_false, ht a ha, ht b hb] at this
      simp [hiE, this]
  · intro h i hi
    by_cases hw : E < i ∧ i ≤ E + p0
    · obtain ⟨hLf, ht⟩ := key i hw.1 hw.2
      have := h i (by omega)
      rw [hLf, Bool.or_false, Bool.or_false, ht a ha, ht b hb]
      simpa [show ¬ i < E + 1 by omega] using this
    · rw [hL i hi, decide_eq_false hw]; simp

theorem trok_trueF (E p0 Bv : Nat) : TrOK E p0 Bv trueF := by
  intro l σ σ0 L _ _ _ _
  simp only [trueF, Fml.trL, Term.trL, ↓reduceIte]
  exact ⟨fun _ => holds_trueF, fun _ _ _ => rfl⟩

theorem trok_conj {E p0 Bv : Nat} {f g : Fml} (hf : TrOK E p0 Bv f) (hg : TrOK E p0 Bv g) :
    TrOK E p0 Bv (.conj f g) := by
  intro l σ σ0 L hl hL hσ hok
  simp only [Fml.trL, holdsMSB_conj, Fml.holds]
  exact and_congr (hf l σ σ0 L hl hL hσ hok.1) (hg l σ σ0 L hl hL hσ hok.2)

theorem trL_all (L : Term) : ∀ fs : List Fml, Fml.trL L (Fml.all fs) = Fml.all (fs.map (Fml.trL L))
  | [] => by simp [Fml.all, trueF, Fml.trL, Term.trL]
  | f :: fs => by simp [Fml.all, Fml.trL, trL_all L fs]

theorem trok_allRange {E p0 Bv n : Nat} {f : Nat → Fml} (hf : ∀ i, TrOK E p0 Bv (f i)) :
    TrOK E p0 Bv (allRange n f) := by
  intro l σ σ0 L hl hL hσ hok
  have e : Fml.trL L (allRange n f) = allRange n (fun i => Fml.trL L (f i)) := by
    unfold allRange; rw [trL_all, List.map_map]; rfl
  rw [e, holdsMSB_allRange, holds_allRange]
  rw [allRange_ok] at hok
  exact forall_congr' fun i => imp_congr_right fun hi => hf i l σ σ0 L hl hL hσ (hok i hi)

theorem trok_ite {E p0 Bv : Nat} {c : Prop} [Decidable c] {g : Fml} (hg : TrOK E p0 Bv g) :
    TrOK E p0 Bv (if c then trueF else g) := by
  split
  · exact trok_trueF E p0 Bv
  · exact hg

theorem phi2F_trok (T E D Z p0 Bv : Nat) (H V : Nat → Nat → Bool) (init : List Nat) :
    TrOK E p0 Bv (phi2F T E D Z H V init) := by
  simp only [phi2F, spF]
  repeat' first
    | apply trok_conj
    | apply trok_allRange
    | apply trok_eqM
    | apply trok_trueF
    | apply trok_ite
    | intro

/-! ## Truncating mantissas to `p₀` bits -/

def trc (δ : Nat) (x : Flt) : Flt := ⟨x.s, x.e, x.k / 2 ^ δ⟩
def ext (δ : Nat) (y : Flt) : Flt := ⟨y.s, y.e, y.k * 2 ^ δ⟩

theorem trc_hlv_dbl_ext (δ : Nat) (y : Flt) : trc δ (hlv (dbl (ext δ y))) = y := by
  cases y; simp [trc, hlv, dbl, ext, Nat.mul_div_cancel _ (Nat.two_pow_pos δ)]

theorem val_dbl_ext (p0 δ : Nat) (y : Flt) :
    val (p0 + δ) (dbl (ext δ y)) = 2 * 2 ^ δ * val p0 y := by
  rw [val_dbl]; simp only [val, ext]; rw [Nat.pow_add]; grind

theorem word_trc {p0 δ E : Nat} (x : Flt) (i : Nat) (h1 : E < i) (h2 : i ≤ E + p0) :
    bit (p0 + δ) E x i = bit p0 E (trc δ (hlv x)) i := by
  unfold bit trc hlv
  rw [ifN (by omega), ifN (by omega), ifP (by omega), ifN (by omega), ifN (by omega),
    ifP (by omega), Nat.testBit_div_two_pow]
  congr 1; omega

theorem out_copyL {P Ea : Nat} (R : PaperArith P Ea) (T M d : Nat) (ord : Nat → List Nat)
    (xs : Nat → FZ) (hord : ∀ v, (ord v).Perm (List.range d)) (hd2 : 2 ≤ d) (v : Nat)
    (hv : v < 7 + 3 * T + M) (hvd : v < d) (hw : (xs v).wf P Ea) :
    outG R ord xs T M v = reluF (xs v) := by
  unfold outG; rw [netG_lt T M v (by unfold nL; omega)]
  unfold netFn; rw [ifP hv]
  exact pn_copy R (hord v) hd2 xs v hvd hw

theorem trunc_hout {p0 δ Ea E T M d : Nat} (R : PaperArith (p0 + δ) Ea) (ord : Nat → List Nat)
    (hord : ∀ v, (ord v).Perm (List.range d)) (hd : 7 + 3 * T + M ≤ d) (hM : 2 ≤ M)
    (ys : Nat → Flt) (xs : Nat → FZ)
    (hxs : ∀ v, v < 7 + 3 * T + M → xs v = .f (dbl (ext δ (ys v))))
    (hwf : ∀ v, v < 7 + 3 * T + M → (ys v).wf p0 E)
    (hsgn : ∀ v, v < 7 + 3 * T + M → (ys v).s = false)
    (hlo : ∀ v, v < 7 + 3 * T → (ys v).e = 0)
    (hhi : ∀ v, 7 + 3 * T ≤ v → v < 7 + 3 * T + M →
      (ys v).k = 0 ∧ 1 ≤ (ys v).e ∧ (ys v).e ≤ p0)
    (hpEa : p0 + 1 < 2 ^ Ea) :
    ∀ v, v < 7 + 3 * T + M + M + 3 + 2 * T → ∃ A : Arith p0 E,
      trc δ (hlv (outG R ord xs T M v).toFlt) = (netFn T M v).eval A ys := by
  intro v hv
  have hget : outG R ord xs T M v = paperNeuronG R (ord v) xs (ofN (netFn T M v)) := by
    unfold outG; rw [netG_lt T M v (by unfold nL; omega)]
  have hkw : ∀ k, k < 2 ^ p0 → k * 2 ^ δ < 2 ^ (p0 + δ) := fun k hk => by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos δ)
  have hdw : ∀ u, u < 7 + 3 * T + M → (dbl (ext δ (ys u))).wf (p0 + δ) Ea := by
    intro u hu
    refine ⟨?_, hkw _ (hwf u hu).2⟩
    show (ys u).e + 1 < 2 ^ Ea
    by_cases h : u < 7 + 3 * T
    · rw [hlo u h]; omega
    · have := (hhi u (by omega) hu).2.2; omega
  have hds : ∀ u, u < 7 + 3 * T + M → (dbl (ext δ (ys u))).s = false := fun u hu => hsgn u hu
  rw [hget]
  rcases netFn_args' T M v (by omega) hv with ⟨u, hu, hud⟩ | ⟨a, b, hab, ha1, ha, hb⟩
  · rw [hu]
    refine ⟨mkCopyA (ys u) (ys u) (fun _ _ => rfl), ?_⟩
    rw [show ofN (.copy u) = .copy u from rfl,
      pn_copy R (hord v) (by omega) xs u (by omega) (by rw [hxs u hud]; exact hdw u hud),
      hxs u hud, relu_pos (hds u hud)]
    simp [Neuron.eval, mkCopyA, FZ.toFlt, trc_hlv_dbl_ext]
  · rw [hab]
    obtain ⟨hak, hae1, haep⟩ := hhi a ha1 ha
    refine ⟨mkAddA (ys a) (ys b)
      (trc δ (hlv (paperNeuronG R (ord v) xs (ofN (.add a b))).toFlt))
      (fun z _ _ hz hzw hval => ?_), ?_⟩
    · have hze := e_le_of_sum hak hae1 (hlo b hb) (hwf b (by omega)).2 hval
      rw [show ofN (.add a b) = .add a b from rfl,
        pn_add R (hord v) xs a b (by omega) (by omega) (by omega) _ _ (dbl (ext δ z))
          (hxs a ha) (hxs b (by omega)) (hds a ha) (hds b (by omega)) (hdw a ha)
          (hdw b (by omega)) ⟨show z.e + 1 < 2 ^ Ea by omega, hkw _ hzw.2⟩ hz
          (by rw [val_dbl_ext, val_dbl_ext, val_dbl_ext, hval]; grind)]
      simp [FZ.toFlt, trc_hlv_dbl_ext]
    · simp [Neuron.eval, mkAddA]

/-! ## Pins, the `U` gadget, and the mask `Lt` -/

theorem u_bits_rev {P q : Nat} (hq : q + 2 ≤ P) :
    (2 ^ P - 2 ^ (q + 1)) ^^^ (2 ^ (P - 1) + (2 ^ P - 2 ^ (q + 1)) / 2) = 2 ^ q := by
  have h1 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have h2 : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ]; omega
  have h3 : 2 ^ q ≤ 2 ^ (P - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 2 ^ (P - 1) + (2 ^ P - 2 ^ (q + 1)) / 2 = 2 ^ P - 2 ^ q by omega]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, tb_sub_pow (by omega), tb_sub_pow (by omega), Nat.testBit_two_pow]
  by_cases h4 : q + 1 ≤ i <;> by_cases h5 : i < P <;> by_cases h6 : q ≤ i <;> simp [h4, h5, h6] <;>
    omega

section Pins
variable {P Ea : Nat} (R : PaperArith P Ea) (T M d : Nat) (ord : Nat → List Nat) (xs : Nat → FZ)

theorem pin_relu {E : Nat} {σ : Nat → Nat → Bool} {a t : Term} {z : FZ} {x : Flt}
    (hz : z.wf P Ea) (hE : 2 ^ Ea ≤ 2 ^ E) (hx : x.wf P E) (hxs : x.s = false)
    (hx0 : x ≠ ⟨false, 0, 0⟩) (ha : Rep P E σ a (reluF z).toFlt) (ht : Rep P E σ t x) :
    (Fml.eq a t).holdsMSB (1 + E + P) σ ↔ z = .f x := by
  rw [eq_rep ha ht (relu_wf hz hE) hx]
  constructor
  · intro h; exact (relu_toFlt h hx0).1
  · rintro rfl; simp [reluF, hxs, FZ.toFlt]

theorem rep_Lt {E q : Nat} (hq : q ≤ P)
    (h5 : outG R ord xs T M (nL T M + 5) = .f ⟨false, 2, 2 ^ P - 2 ^ q⟩)
    (h1 : outG R ord xs T M (nL T M + 1) = .f ⟨false, 2, 0⟩) :
    Rep P E (fun v i => (outG R ord xs T M v).word P E i) (Lt T M) ⟨true, 2 ^ E - 1, 2 ^ q - 1⟩ := by
  intro i hi
  have hx := rep_xor (rep_fz (P := P) (E := E) _ _ _ h5) (rep_fz (P := P) (E := E) _ _ _ h1) i hi
  have e : fX ⟨false, 2, 2 ^ P - 2 ^ q⟩ ⟨false, 2, 0⟩ = ⟨false, 0, 2 ^ P - 2 ^ q⟩ := by simp [fX]
  rw [e] at hx
  show (!(Term.xor _ _).evMSB _ _ i) = _
  rw [hx]
  unfold bit
  by_cases h0 : i = 0
  · simp [h0]
  by_cases hE : i ≤ E
  · rw [ifN h0, ifP hE, ifN h0, ifP hE, Nat.testBit_two_pow_sub_one]; simp; omega
  rw [ifN h0, ifN hE, ifP (by omega), ifN h0, ifN hE, ifP (by omega), tb_sub_pow hq,
    Nat.testBit_two_pow_sub_one]
  by_cases h : E + P - i < q <;> simp [h] <;> omega

theorem Lt_window {E p0 q : Nat} (hPq : P = p0 + q)
    (h5 : outG R ord xs T M (nL T M + 5) = .f ⟨false, 2, 2 ^ P - 2 ^ q⟩)
    (h1 : outG R ord xs T M (nL T M + 1) = .f ⟨false, 2, 0⟩) :
    ∀ i, i < 1 + E + P → (Lt T M).evMSB (1 + E + P) (fun v i => (outG R ord xs T M v).word P E i) i
      = !decide (E < i ∧ i ≤ E + p0) := by
  intro i hi
  rw [rep_Lt R T M ord xs (by omega) h5 h1 i hi]
  unfold bit
  by_cases h0 : i = 0
  · simp [h0]
  by_cases hE : i ≤ E
  · rw [ifN h0, ifP hE, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega : i - 1 < E),
      decide_eq_false (by omega : ¬ (E < i ∧ i ≤ E + p0))]; rfl
  rw [ifN h0, ifN hE, ifP (by omega), Nat.testBit_two_pow_sub_one]
  by_cases h : E + P - i < q
  · rw [decide_eq_true h, decide_eq_false (by omega : ¬ (E < i ∧ i ≤ E + p0))]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega : E < i ∧ i ≤ E + p0)]; rfl

theorem out_mark (i a : Nat) (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hi : i < M) (hdd : 7 + 3 * T + M ≤ d) (hJ : xs 0 = .f ⟨false, 1, 0⟩)
    (hX : xs (7 + 3 * T + i) = .f ⟨false, a + 1, 0⟩) (ha1 : 1 ≤ a) (haP : a ≤ P)
    (ha : a + 1 < 2 ^ Ea) :
    outG R ord xs T M (7 + 3 * T + M + i) = .f ⟨false, a + 1, 2 ^ (P - a)⟩ := by
  unfold outG; rw [netG_lt T M _ (by unfold nL; omega)]
  unfold netFn
  rw [ifN (by omega), ifP (by omega),
    show 7 + 3 * T + (7 + 3 * T + M + i - (7 + 3 * T + M)) = 7 + 3 * T + i by omega]
  have hEP : 2 ^ a * 2 ^ (P - a) = 2 ^ P := by rw [← Nat.pow_add]; congr 1; omega
  have hPa : 2 ^ (P - a) < 2 ^ P := Nat.pow_lt_pow_right (by decide) (by omega)
  exact pn_add R (hord _) xs _ 0 (by omega) (by omega) (by omega) _ _ _ hX hJ rfl rfl
    (fwf ha (Nat.two_pow_pos P)) (fwf (by omega) (Nat.two_pow_pos P)) (fwf ha hPa) rfl
    (by simp only [val, Nat.pow_succ]; grind)

theorem ush_val {q : Nat} (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hdU : 7 + 3 * T + M < d) (hP2 : P + 2 = 2 ^ Ea) (hq : q + 2 ≤ P) (k : Nat)
    (hU : xs (7 + 3 * T + M) = .f ⟨false, 1, k⟩) (hk : k < 2 ^ P) (hk2 : k % 2 = 0) :
    outG R ord xs T M (nL T M + 5) = .f ⟨false, 2, 2 ^ (P - 1) + k / 2⟩ := by
  have hP1 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [outG_nL R T M ord xs 5 (by omega)]
  exact pn_addB R (hord _) hd2 xs 4 _ hdU _ ⟨false, 2, 0⟩ _ hU rfl (fwf (by omega) hk)
    (fwf (by omega) (Nat.two_pow_pos P)) rfl (by simp [val] <;> omega) (fwf (by omega) (by omega))
    rfl (by obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
            simp only [val, show 2 * j / 2 = j by omega]; rw [hP1]; grind)

/-- The pins and the `U` gadget hold iff `J = 2`, `X_i = 2^(ex i + 1)`,
`U = 2 (1 + Σ_{j<p₀} 2^{-j})`, and the free inputs have sign 0, exponent 1, zero tail. -/
theorem pins_iff {K p0 q : Nat} (ex : Nat → Nat) (hd2 : 2 ≤ d)
    (hord : ∀ v, (ord v).Perm (List.range d)) (hdU : 7 + 3 * T + M < d)
    (hwf : ∀ v, v < d → (xs v).wf P Ea) (hKE : Ea = K + 2) (hP2 : P + 2 = 2 ^ Ea)
    (hPq : P = p0 + q) (hp0 : 2 ≤ p0) (hM4 : 4 ≤ M)
    (hex : ∀ i, i < M → 1 ≤ ex i ∧ ex i ≤ p0) (hex3 : ex 3 = p0)
    (hYk : ∀ j, j ≤ K + 1 → outG R ord xs T M (oYk T M j) = .f ⟨false, 2 ^ j, 0⟩) :
    (pinFml T M (Ea + 1) ex).holdsMSB (1 + (Ea + 1) + P)
        (fun v i => (outG R ord xs T M v).word P (Ea + 1) i) ↔
      xs 0 = .f ⟨false, 1, 0⟩ ∧
      (∀ i, i < M → xs (7 + 3 * T + i) = .f ⟨false, ex i + 1, 0⟩) ∧
      xs (7 + 3 * T + M) = .f ⟨false, 1, 2 ^ P - 2 ^ (q + 1)⟩ ∧
      (∀ u, u < 6 + 3 * T → ∃ k, xs (u + 1) = .f ⟨false, 1, k⟩ ∧ k % 2 ^ q = 0) := by
  obtain ⟨c0, c1, -, -⟩ := consts_val R T M d ord xs hd2 hord hP2 (by omega)
  have hEE : 2 ^ (Ea + 1) = 2 * 2 ^ Ea := by rw [Nat.pow_succ]; omega
  have hE : 2 ^ Ea ≤ 2 ^ (Ea + 1) := by omega
  have hqP : 2 ^ q ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
  have hq1 : 2 ^ (q + 1) ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
  have hq2 : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ]; omega
  have hP1 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hq0 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hPEa : P < 2 ^ Ea := by omega
  have hrexp : ∀ v, v < 2 ^ Ea → Rep P (Ea + 1) (fun v i => (outG R ord xs T M v).word P (Ea + 1) i)
      (expT T M v (Ea + 1 - 1)) ⟨false, v, 0⟩ := by
    intro v hv
    have := rep_expT (P := P) (E := Ea + 1) (outG R ord xs T M) T M v Ea
      (fun j hj => hYk j (by omega)) Ea (Nat.le_refl _)
    rw [Nat.mod_eq_of_lt hv] at this; rw [Nat.add_sub_cancel]; exact this
  have rv : ∀ v, v < 7 + 3 * T + M → Rep P (Ea + 1)
      (fun v i => (outG R ord xs T M v).word P (Ea + 1) i) (.var v) (reluF (xs v)).toFlt := by
    intro v hv
    have := rep_out (P := P) (E := Ea + 1) (outG R ord xs T M) v
    rwa [out_copyL R T M d ord xs hord hd2 v hv (by omega) (hwf v (by omega))] at this
  have r4 : Rep P (Ea + 1) (fun v i => (outG R ord xs T M v).word P (Ea + 1) i)
      (.var (nL T M + 4)) (reluF (xs (7 + 3 * T + M))).toFlt := by
    have := rep_out (P := P) (E := Ea + 1) (outG R ord xs T M) (nL T M + 4)
    rwa [outG_nL R T M ord xs 4 (by omega),
      show [NeuronG.constB 2, .constB 4, .constB 3, .constB 5, .copy (7 + 3 * T + M),
        .addB (7 + 3 * T + M) 4].getD 4 (.constB 0) = .copy (7 + 3 * T + M) from rfl,
      pn_copy R (hord _) hd2 xs _ hdU (hwf _ hdU)] at this
  have rN0 := rep_fz (P := P) (E := Ea + 1) _ _ _ c0
  have rN1 := rep_fz (P := P) (E := Ea + 1) _ _ _ c1
  have rz : Rep P (Ea + 1) (fun v i => (outG R ord xs T M v).word P (Ea + 1) i) (.const 0)
      ⟨false, 0, 0⟩ := rep_const (Nat.two_pow_pos P)
  have r1 : Rep P (Ea + 1) (fun v i => (outG R ord xs T M v).word P (Ea + 1) i) (.const 1)
      ⟨false, 0, 1⟩ := rep_const (by omega)
  have w10 : Flt.wf P (Ea + 1) ⟨false, 1, 0⟩ := fwf (by omega) (Nat.two_pow_pos P)
  have w00 : Flt.wf P (Ea + 1) ⟨false, 0, 0⟩ := fwf (by omega) (Nat.two_pow_pos P)
  have wL : Flt.wf P (Ea + 1) ⟨false, 2 ^ Ea - 1, 0⟩ := fwf (by omega) (Nat.two_pow_pos P)
  have wLt : Flt.wf P (Ea + 1) ⟨true, 2 ^ (Ea + 1) - 1, 2 ^ q - 1⟩ := fwf (by omega) (by omega)
  have hne : ∀ e k : Nat, e ≠ 0 → (⟨false, e, k⟩ : Flt) ≠ ⟨false, 0, 0⟩ :=
    fun e k h h' => h (congrArg Flt.e h')
  -- the X pins and `J`
  have A1 := pin_relu (hwf 0 (by omega)) hE w10 rfl (hne 1 0 (by omega)) (rv 0 (by omega)) rN0
  have A2 : (∀ i, i < M → (Fml.eq (.var (7 + 3 * T + i)) (expT T M (ex i + 1) (Ea + 1 - 1))).holdsMSB
      (1 + (Ea + 1) + P) (fun v i => (outG R ord xs T M v).word P (Ea + 1) i)) ↔
      ∀ i, i < M → xs (7 + 3 * T + i) = .f ⟨false, ex i + 1, 0⟩ :=
    forall_congr' fun i => imp_congr_right fun hi => by
      have := hex i hi
      exact pin_relu (hwf _ (by omega)) hE (fwf (by omega) (Nat.two_pow_pos P)) rfl
        (hne _ 0 (by omega)) (rv _ (by omega)) (hrexp _ (by omega))
  -- the `U` gadget, given its value
  have UV : ∀ k, xs (7 + 3 * T + M) = .f ⟨false, 1, k⟩ → k < 2 ^ P → k % 2 = 0 →
      xs 0 = .f ⟨false, 1, 0⟩ → (∀ i, i < M → xs (7 + 3 * T + i) = .f ⟨false, ex i + 1, 0⟩) →
      ((Fml.eq (Term.xor (.var (nL T M + 4)) (.var (nL T M + 5)))
        (.or (Term.xor (.var (7 + 3 * T + M + 3)) (.var (7 + 3 * T + 3)))
          (.or (.var (nL T M)) (.var (nL T M + 1))))).holdsMSB (1 + (Ea + 1) + P)
        (fun v i => (outG R ord xs T M v).word P (Ea + 1) i) ↔ k = 2 ^ P - 2 ^ (q + 1)) := by
    intro k hU hk hk2 hJ hX
    have r4' : Rep P (Ea + 1) (fun v i => (outG R ord xs T M v).word P (Ea + 1) i)
        (.var (nL T M + 4)) ⟨false, 1, k⟩ := by rw [hU] at r4; exact r4
    have r5 := rep_fz (P := P) (E := Ea + 1) _ _ _
      (ush_val R T M d ord xs (q := q) hd2 hord hdU hP2 (by omega) k hU hk hk2)
    have hX3 := hX 3 (by omega)
    rw [hex3] at hX3
    have rm := rep_fz (P := P) (E := Ea + 1) _ _ _
      (out_mark R T M d ord xs 3 p0 hd2 hord (by omega) (by omega) hJ hX3 (by omega) (by omega)
        (by omega))
    have rx : Rep P (Ea + 1) (fun v i => (outG R ord xs T M v).word P (Ea + 1) i)
        (.var (7 + 3 * T + 3)) ⟨false, p0 + 1, 0⟩ := by
      have := rv (7 + 3 * T + 3) (by omega); rw [hX3] at this; exact this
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
  have rL := hrexp (2 ^ Ea - 1) (by omega)
  have hU3 : ∀ x : Flt, x.wf P Ea → (reluF (xs (7 + 3 * T + M))).toFlt = x →
      ((Fml.eq (.and (.var (nL T M + 4)) (expT T M (2 ^ Ea - 1) (Ea + 1 - 1))) (.var (nL T M))).holdsMSB
        (1 + (Ea + 1) + P) (fun v i => (outG R ord xs T M v).word P (Ea + 1) i) ↔ x.e = 1) ∧
      ((Fml.eq (.and (.var (nL T M + 4)) (.const 1)) (.const 0)).holdsMSB
        (1 + (Ea + 1) + P) (fun v i => (outG R ord xs T M v).word P (Ea + 1) i) ↔ x.k % 2 = 0) := by
    intro x hxw hx
    rw [hx] at r4
    rw [eq_rep (rep_and r4 rL) rN0 (fA_wf wL) w10, eq_rep (rep_and r4 r1) rz (fA_wf
      (fwf (by omega) (by omega))) w00]
    simp only [fA, Flt.mk.injEq, Bool.and_false, Nat.and_zero, true_and, and_true,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hxw.1]
    have := Nat.and_two_pow_sub_one_eq_mod x.k 1
    simp only [Nat.pow_one, show 2 - 1 = 1 from rfl] at this
    rw [this]
  have hfree : ∀ x : Flt, x.wf P Ea → ∀ u, u < 6 + 3 * T → (reluF (xs (u + 1))).toFlt = x →
      (q + 2 ≤ P → outG R ord xs T M (nL T M + 5) = .f ⟨false, 2, 2 ^ P - 2 ^ q⟩ →
      ((Fml.eq (.and (.var (u + 1)) (Lt T M)) (.var (nL T M))).holdsMSB
        (1 + (Ea + 1) + P) (fun v i => (outG R ord xs T M v).word P (Ea + 1) i) ↔
        x.s = false ∧ x.e = 1 ∧ x.k % 2 ^ q = 0)) := by
    intro x hxw u hu hx _ h5
    have ru := rv (u + 1) (by omega)
    rw [hx] at ru
    rw [eq_rep (rep_and ru (rep_Lt R T M ord xs (by omega) h5 c1)) rN0 (fA_wf wLt) w10]
    simp only [fA, Flt.mk.injEq, Bool.and_true, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show x.e < 2 ^ (Ea + 1) by have := hxw.1; omega)]
  have hUsh : xs (7 + 3 * T + M) = .f ⟨false, 1, 2 ^ P - 2 ^ (q + 1)⟩ →
      outG R ord xs T M (nL T M + 5) = .f ⟨false, 2, 2 ^ P - 2 ^ q⟩ := by
    intro hU
    rw [ush_val R T M d ord xs (q := q) hd2 hord hdU hP2 (by omega) _ hU (by omega) (by omega)]
    congr 2; omega
  constructor
  · rintro ⟨hJ, hX, h3, h4, h5, h6⟩
    have hxw := relu_wf (E := Ea) (hwf _ hdU) (Nat.le_refl _)
    obtain ⟨e3, e4⟩ := hU3 _ hxw rfl
    have he := e3.mp h3
    have hk2 := e4.mp h4
    generalize hx : (reluF (xs (7 + 3 * T + M))).toFlt = x at he hk2 hxw
    obtain ⟨hUf, hus⟩ := relu_toFlt hx (fun h => by rw [h] at he; simp at he)
    have hUf' : xs (7 + 3 * T + M) = .f ⟨false, 1, x.k⟩ := by
      rw [hUf]; cases x; simp only at hus he ⊢; rw [hus, he]
    have hk := (UV _ hUf' hxw.2 hk2 hJ hX).mp h5
    rw [hk] at hUf'
    refine ⟨hJ, hX, hUf', fun u hu => ?_⟩
    have hxw' := relu_wf (E := Ea) (hwf (u + 1) (by omega)) (Nat.le_refl _)
    obtain ⟨hs, he1, hkq⟩ := (hfree _ hxw' u hu rfl (by omega) (hUsh hUf')).mp (h6 u hu)
    generalize hy : (reluF (xs (u + 1))).toFlt = y at hs he1 hkq
    obtain ⟨hf, -⟩ := relu_toFlt hy (fun h => by rw [h] at he1; simp at he1)
    refine ⟨y.k, ?_, hkq⟩
    rw [hf]; cases y; simp only at hs he1 ⊢; rw [hs, he1]
  · rintro ⟨hJ, hX, hU, hF⟩
    have hxU : (reluF (xs (7 + 3 * T + M))).toFlt = ⟨false, 1, 2 ^ P - 2 ^ (q + 1)⟩ := by
      rw [hU]; rfl
    obtain ⟨e3, e4⟩ := hU3 _ (fwf (by omega) (by omega)) hxU
    refine ⟨hJ, hX, e3.mpr rfl, e4.mpr (by simp; omega), (UV _ hU (by omega) (by omega) hJ hX).mpr rfl,
      fun u hu => ?_⟩
    obtain ⟨k, hk, hkq⟩ := hF u hu
    have hkw := (hwf (u + 1) (by omega)); rw [hk] at hkw
    exact (hfree ⟨false, 1, k⟩ hkw u hu (by rw [hk]; rfl) (by omega) (hUsh hU)).mpr ⟨rfl, rfl, hkq⟩

theorem ush_full {q : Nat} (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hdU : 7 + 3 * T + M < d) (hP2 : P + 2 = 2 ^ Ea) (hq : q + 2 ≤ P)
    (hU : xs (7 + 3 * T + M) = .f ⟨false, 1, 2 ^ P - 2 ^ (q + 1)⟩) :
    outG R ord xs T M (nL T M + 5) = .f ⟨false, 2, 2 ^ P - 2 ^ q⟩ := by
  have hq1 : 2 ^ (q + 1) ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
  have hq2 : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ]; omega
  have hP1 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hq0 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  rw [ush_val R T M d ord xs (q := q) hd2 hord hdU hP2 hq _ hU (by omega) (by omega)]
  congr 2; omega

end Pins

/-! ## Assembly -/

theorem main_msb {P Ea K W N p0 δ T M d : Nat} {H V : Nat → Nat → Bool} {init : List Nat}
    {ex : Nat → Nat} (R : PaperArith P Ea) (ord : Nat → List Nat)
    (hord : ∀ v, (ord v).Perm (List.range d)) (hPδ : P = p0 + δ)
    (hW : 1 ≤ W) (hN : N = W * W) (hp0 : p0 = N + W) (hKE : Ea = K + 2)
    (hP2 : p0 + δ + 2 = 2 ^ Ea) (hKP : 2 * 2 ^ K ≤ p0 + δ)
    (hd : d = 7 + 3 * T + M + 1 + 2 * K) (hM : M = init.length + 4) (hm : init.length ≤ W)
    (hT : ∀ t ∈ init, t < T)
    (hex0 : ex 0 = 1) (hex1 : ex 1 = W) (hex2 : ex 2 = N) (hex3 : ex 3 = p0)
    (hexc : ∀ c, ex (4 + c) = c + 1) :
    (∃ xs : Nat → FZ, (∀ v, v < d → (xs v).wf P Ea) ∧
      (Fml.conj (allRange K (stepFml T M)) (Fml.conj (pinFml T M (Ea + 1) ex)
        (Fml.trL (Lt T M) (phi2F T (Ea + 1) (7 + 3 * T + M) (7 + 3 * T + M + M) H V init)))).holdsMSB
        (1 + (Ea + 1) + P) (fun v i => (outG R ord xs T M v).word P (Ea + 1) i))
      ↔ SolvW W T H V init := by
  subst hPδ
  have hNW : W ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left W hW
  have hexr := hexr_of (M := M) hW hN hp0 hex0 hex1 hex2 hex3 hexc (by omega)
  have h4Ea : 2 ^ Ea % 4 = 0 := by
    rw [hKE, Nat.pow_add]; simp
  have hEE : 2 ^ (Ea + 1) = 2 * 2 ^ Ea := by rw [Nat.pow_succ]; omega
  have hpE : p0 < 2 ^ (Ea + 1) := by omega
  have hpEa : p0 + 1 < 2 ^ Ea := by omega
  have hd2 : 2 ≤ d := by omega
  have hdel : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
  -- the tiling part, for any `xs` whose pins hold
  have tiling : ∀ xs : Nat → FZ, (∀ v, v < d → (xs v).wf (p0 + δ) Ea) →
      (∀ j, j ≤ K + 1 → outG R ord xs T M (oYk T M j) = .f ⟨false, 2 ^ j, 0⟩) →
      xs (7 + 3 * T + M) = .f ⟨false, 1, 2 ^ (p0 + δ) - 2 ^ (δ + 1)⟩ →
      ∀ ys : Nat → Flt, (∀ v, v < 7 + 3 * T + M → xs v = .f (dbl (ext δ (ys v)))) →
      (∀ v, v < 7 + 3 * T + M → (ys v).wf p0 (Ea + 1)) → ys 0 = ⟨false, 0, 0⟩ →
      (∀ u, u < 6 + 3 * T → (ys (u + 1)).s = false ∧ (ys (u + 1)).e = 0) →
      (∀ i, i < M → ys (7 + 3 * T + i) = ⟨false, ex i, 0⟩) →
      ((Fml.trL (Lt T M) (phi2F T (Ea + 1) (7 + 3 * T + M) (7 + 3 * T + M + M) H V init)).holdsMSB
        (1 + (Ea + 1) + (p0 + δ)) (fun v i => (outG R ord xs T M v).word (p0 + δ) (Ea + 1) i) ↔
        GoodP p0 W N T H V init (fun v j => mb p0 (ys v) j)) := by
    intro xs hwf hYk hU ys hxs hwfy hJ hfree hX
    obtain ⟨-, c1, -, -⟩ := consts_val R T M d ord xs hd2 hord hP2 (by omega)
    have hUsh := ush_full R T M d ord xs (q := δ) hd2 hord (by omega) hP2 (by omega) hU
    have hLw := Lt_window R T M ord xs (E := Ea + 1) (p0 := p0) (q := δ) rfl hUsh c1
    have hlo : ∀ v, v < 7 + 3 * T → (ys v).e = 0 := by
      intro v hv
      by_cases h0 : v = 0
      · subst h0; rw [hJ]
      · have := (hfree (v - 1) (by omega)).2
        rwa [show v - 1 + 1 = v by omega] at this
    have hhi : ∀ v, 7 + 3 * T ≤ v → v < 7 + 3 * T + M →
        (ys v).k = 0 ∧ 1 ≤ (ys v).e ∧ (ys v).e ≤ p0 := by
      intro v h1 h2
      have := hX (v - (7 + 3 * T)) (by omega)
      rw [show 7 + 3 * T + (v - (7 + 3 * T)) = v by omega] at this
      rw [this]
      exact ⟨rfl, (hexr _ (by omega)).1, (hexr _ (by omega)).2⟩
    have hout := trunc_hout R ord hord (by omega) (by omega) ys xs hxs hwfy (sgn_of ys hJ hfree hX)
      hlo hhi hpEa
    refine ((phi2F_trok T (Ea + 1) (7 + 3 * T + M) (7 + 3 * T + M + M) p0
      (7 + 3 * T + M + M + 3 + 2 * T) H V init) _ _
      (fun v i => bit p0 (Ea + 1) (trc δ (hlv (outG R ord xs T M v).toFlt)) i) (Lt T M) (by omega)
      hLw (fun v i h1 h2 => by simp only [word_toFlt]; exact word_trc _ i h1 h2)
      (phi2_ok T (Ea + 1) M H V init (by omega) hT)).trans ?_
    exact phi2_iff_out _ ys hW hN hp0 hpE hM hm hT hex0 hex1 hex2 hex3 hexc hwfy hJ hfree hX hout
  constructor
  · rintro ⟨xs, hwf, hb, hpin, htil⟩
    obtain ⟨hbi, hbv⟩ := basis_iff (E := Ea + 1) R T M d ord xs K hd2 hord (by omega) hwf rfl hP2
      h4Ea hKP (by omega)
    have hYk := hbv (fun s hs => ((hbi.mp hb) s hs).1)
    obtain ⟨hJ, hX, hU, hF⟩ := (pins_iff R T M d ord xs (q := δ) ex hd2 hord (by omega) hwf hKE
      hP2 rfl (by omega) (by omega) hexr hex3 hYk).mp hpin
    let ys : Nat → Flt := fun v => trc δ (hlv (xs v).toFlt)
    have hxs : ∀ v, v < 7 + 3 * T + M → xs v = .f (dbl (ext δ (ys v))) := by
      intro v hv
      show _ = FZ.f (dbl (ext δ (trc δ (hlv (xs v).toFlt))))
      by_cases h0 : v = 0
      · subst h0; rw [hJ]; simp [trc, hlv, dbl, ext, FZ.toFlt]
      by_cases h1 : v < 7 + 3 * T
      · obtain ⟨k, hk, hkq⟩ := hF (v - 1) (by omega)
        rw [show v - 1 + 1 = v by omega] at hk
        rw [hk]
        simp [trc, hlv, dbl, ext, FZ.toFlt, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hkq)]
      · have := hX (v - (7 + 3 * T)) (by omega)
        rw [show 7 + 3 * T + (v - (7 + 3 * T)) = v by omega] at this
        rw [this]; simp [trc, hlv, dbl, ext, FZ.toFlt]
    have hwfy : ∀ v, v < 7 + 3 * T + M → (ys v).wf p0 (Ea + 1) := by
      intro v hv
      have h := hwf v (by omega)
      rw [hxs v hv] at h
      obtain ⟨h1, h2⟩ := h
      change (ys v).e + 1 < 2 ^ Ea at h1
      change (ys v).k * 2 ^ δ < 2 ^ (p0 + δ) at h2
      rw [Nat.pow_add] at h2
      exact ⟨by omega, Nat.lt_of_mul_lt_mul_right h2⟩
    have hJy : ys 0 = ⟨false, 0, 0⟩ := by
      show trc δ (hlv (xs 0).toFlt) = _; rw [hJ]; simp [trc, hlv, FZ.toFlt]
    have hfreey : ∀ u, u < 6 + 3 * T → (ys (u + 1)).s = false ∧ (ys (u + 1)).e = 0 := by
      intro u hu
      obtain ⟨k, hk, _⟩ := hF u hu
      show (trc δ (hlv (xs (u + 1)).toFlt)).s = false ∧ (trc δ (hlv (xs (u + 1)).toFlt)).e = 0
      rw [hk]; simp [trc, hlv, FZ.toFlt]
    have hXy : ∀ i, i < M → ys (7 + 3 * T + i) = ⟨false, ex i, 0⟩ := by
      intro i hi
      show trc δ (hlv (xs _).toFlt) = _
      rw [hX i hi]; simp [trc, hlv, FZ.toFlt]
    exact good_solvable hW hN hp0 hm hT
      ((tiling xs hwf hYk hU ys hxs hwfy hJy hfreey hXy).mp htil)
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
    have hwfy : ∀ v, v < 7 + 3 * T + M → (ys v).wf p0 (Ea + 1) := fun v hv =>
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
    let xs : Nat → FZ := fun v =>
      if v < 7 + 3 * T + M then .f (dbl (ext δ (ys v)))
      else if v = 7 + 3 * T + M then .f ⟨false, 1, 2 ^ (p0 + δ) - 2 ^ (δ + 1)⟩
      else if (v - (7 + 3 * T + M) - 1) % 2 = 0 then
        .f ⟨false, 2 * 2 ^ ((v - (7 + 3 * T + M) - 1) / 2 + 1), 0⟩
      else .f ⟨false, 0, 2 ^ (p0 + δ - 2 ^ ((v - (7 + 3 * T + M) - 1) / 2 + 1))⟩
    have hxlo : ∀ v, v < 7 + 3 * T + M → xs v = .f (dbl (ext δ (ys v))) := fun v hv => ifP hv
    have hxU : xs (7 + 3 * T + M) = .f ⟨false, 1, 2 ^ (p0 + δ) - 2 ^ (δ + 1)⟩ := by
      show (if _ then _ else _) = _
      rw [ifN (by omega), ifP rfl]
    have hxY : ∀ s, xs (iY T M s) = .f ⟨false, 2 * 2 ^ (s + 1), 0⟩ := by
      intro s
      show (if _ then _ else _) = _
      unfold iY
      rw [ifN (by omega), ifN (by omega), ifP (by omega),
        show (7 + 3 * T + M + 1 + 2 * s - (7 + 3 * T + M) - 1) / 2 = s by omega]
    have hxZ : ∀ s, xs (iZ T M s) = .f ⟨false, 0, 2 ^ (p0 + δ - 2 ^ (s + 1))⟩ := by
      intro s
      show (if _ then _ else _) = _
      unfold iZ
      rw [ifN (by omega), ifN (by omega), ifN (by omega),
        show (7 + 3 * T + M + 2 + 2 * s - (7 + 3 * T + M) - 1) / 2 = s by omega]
    have hwfx : ∀ v, v < d → (xs v).wf (p0 + δ) Ea := by
      intro v hv
      by_cases h1 : v < 7 + 3 * T + M
      · rw [hxlo v h1]
        exact ⟨show (ys v).e + 1 < 2 ^ Ea by have := hle v h1; omega,
          show (ys v).k * 2 ^ δ < 2 ^ (p0 + δ) by
            rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right (kOf_lt _ _) (Nat.two_pow_pos δ)⟩
      by_cases h2 : v = 7 + 3 * T + M
      · subst h2; rw [hxU]
        have := Nat.two_pow_pos (δ + 1)
        have := Nat.two_pow_pos (p0 + δ)
        exact fwf (by omega) (by omega)
      have hs : (v - (7 + 3 * T + M) - 1) / 2 < K := by omega
      have hpow : 2 ^ ((v - (7 + 3 * T + M) - 1) / 2 + 1) ≤ 2 ^ K :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpos := Nat.two_pow_pos ((v - (7 + 3 * T + M) - 1) / 2 + 1)
      by_cases h3 : (v - (7 + 3 * T + M) - 1) % 2 = 0
      · rw [show v = iY T M ((v - (7 + 3 * T + M) - 1) / 2) by unfold iY; omega, hxY]
        exact fwf (by omega) (Nat.two_pow_pos _)
      · rw [show v = iZ T M ((v - (7 + 3 * T + M) - 1) / 2) by unfold iZ; omega, hxZ]
        exact fwf (by omega) (Nat.pow_lt_pow_right (by decide) (by omega))
    obtain ⟨hbi, hbv⟩ := basis_iff (E := Ea + 1) R T M d ord xs K hd2 hord (by omega) hwfx rfl hP2
      h4Ea hKP (by omega)
    have hYk := hbv (fun s _ => hxY s)
    have hJx : xs 0 = .f ⟨false, 1, 0⟩ := by
      rw [hxlo 0 (by omega)]; show FZ.f (dbl (ext δ (ys 0))) = _; rw [hJ]; simp [dbl, ext]
    have hXx : ∀ i, i < M → xs (7 + 3 * T + i) = .f ⟨false, ex i + 1, 0⟩ := by
      intro i hi; rw [hxlo _ (by omega), hX i hi]; simp [dbl, ext]
    have hFx : ∀ u, u < 6 + 3 * T → ∃ k, xs (u + 1) = .f ⟨false, 1, k⟩ ∧ k % 2 ^ δ = 0 := by
      intro u hu
      refine ⟨(ys (u + 1)).k * 2 ^ δ, ?_, Nat.mul_mod_left _ _⟩
      rw [hxlo _ (by omega)]
      obtain ⟨hs, he⟩ := hfree u hu
      show FZ.f ⟨(ys (u + 1)).s, (ys (u + 1)).e + 1, (ys (u + 1)).k * 2 ^ δ⟩ = _
      rw [hs, he]
    refine ⟨xs, hwfx, hbi.mpr (fun s _ => ⟨hxY s, hxZ s⟩),
      (pins_iff R T M d ord xs (q := δ) ex hd2 hord (by omega) hwfx hKE hP2 rfl (by omega)
        (by omega) hexr hex3 hYk).mpr ⟨hJx, hXx, hxU, hFx⟩, ?_⟩
    apply (tiling xs hwfx hYk hxU ys hxlo hwfy hJ hfree hX).mpr
    rw [hF]
    exact complete_good hW hN hp0 hm hτ hinit hH hV

/-! ## The reduction `reduceMSB` -/

/-- `p = 4·4^n - 2 = 2^(E-1) - 2`, `E = 2n + 3`; the tiling lives on mantissa positions
`1..p₀`, `p₀ = 4^n + 2^n`; `d = 7 + 3T + M + 1 + 2·(2n)` inputs. -/
def reduceMSB (I : TilingInst) : InstMSB where
  p := 4 * 4 ^ I.n - 2
  E := 2 * I.n + 3
  d := 7 + 3 * I.T + (I.init.length + 4) + 1 + 2 * (2 * I.n)
  net := (List.range (nL I.T (I.init.length + 4) + 6 + 6 * (2 * I.n))).map
    (netG I.T (I.init.length + 4))
  phi1 := trueF
  phi2 := .conj (allRange (2 * I.n) (stepFml I.T (I.init.length + 4)))
    (.conj (pinFml I.T (I.init.length + 4) (2 * I.n + 3) (mkExp I.n))
      (Fml.trL (Lt I.T (I.init.length + 4))
        (phi2F I.T (2 * I.n + 3) (7 + 3 * I.T + (I.init.length + 4))
          (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4)) I.H I.V I.init)))

/-! ### Variable bounds -/

theorem Term.ok_mono {Bv Bv' Bc : Nat} (h : Bv ≤ Bv') : ∀ t : Term, t.ok Bv Bc → t.ok Bv' Bc
  | .var _, ht => Nat.lt_of_lt_of_le ht h
  | .const _, ht => ht
  | .not t, ht => Term.ok_mono h t ht
  | .and a b, ht => ⟨Term.ok_mono h a ht.1, Term.ok_mono h b ht.2⟩
  | .or a b, ht => ⟨Term.ok_mono h a ht.1, Term.ok_mono h b ht.2⟩

theorem Fml.ok_mono {Bv Bv' Bc : Nat} (h : Bv ≤ Bv') : ∀ f : Fml, f.ok Bv Bc → f.ok Bv' Bc
  | .eq a b, hf => ⟨Term.ok_mono h a hf.1, Term.ok_mono h b hf.2⟩
  | .neg f, hf => Fml.ok_mono h f hf
  | .conj f g, hf => ⟨Fml.ok_mono h f hf.1, Fml.ok_mono h g hf.2⟩

theorem Term.ok_trL {Bv Bc Bc' : Nat} {L : Term} (hL : L.ok Bv Bc) :
    ∀ t : Term, t.ok Bv Bc' → (Term.trL L t).ok Bv Bc
  | .var _, ht => ht
  | .const _, _ => by
    simp only [Term.trL]; split
    · exact Nat.two_pow_pos Bc
    · exact hL
  | .not t, ht => Term.ok_trL hL t ht
  | .and a b, ht => ⟨Term.ok_trL hL a ht.1, Term.ok_trL hL b ht.2⟩
  | .or a b, ht => ⟨Term.ok_trL hL a ht.1, Term.ok_trL hL b ht.2⟩

theorem Fml.ok_trL {Bv Bc Bc' : Nat} {L : Term} (hL : L.ok Bv Bc) :
    ∀ f : Fml, f.ok Bv Bc' → (Fml.trL L f).ok Bv Bc
  | .eq a b, hf => ⟨Term.ok_trL hL a hf.1, Term.ok_trL hL b hf.2⟩
  | .neg f, hf => Fml.ok_trL hL f hf
  | .conj f g, hf => ⟨Fml.ok_trL hL f hf.1, Fml.ok_trL hL g hf.2⟩

theorem Term.evMSB_congr {Bv Bc l i : Nat} {σ σ' : Nat → Nat → Bool}
    (h : ∀ v, v < Bv → σ v i = σ' v i) : ∀ t : Term, t.ok Bv Bc → t.evMSB l σ i = t.evMSB l σ' i
  | .var v, ht => h v ht
  | .const _, _ => rfl
  | .not t, ht => by simp only [Term.evMSB, Term.evMSB_congr h t ht]
  | .and a b, ht => by simp only [Term.evMSB, Term.evMSB_congr h a ht.1, Term.evMSB_congr h b ht.2]
  | .or a b, ht => by simp only [Term.evMSB, Term.evMSB_congr h a ht.1, Term.evMSB_congr h b ht.2]

theorem Fml.holdsMSB_congr {Bv Bc l : Nat} {σ σ' : Nat → Nat → Bool}
    (h : ∀ v, v < Bv → ∀ i, σ v i = σ' v i) :
    ∀ f : Fml, f.ok Bv Bc → (f.holdsMSB l σ ↔ f.holdsMSB l σ')
  | .eq a b, hf => by
    simp only [Fml.holdsMSB]
    exact forall_congr' fun i => imp_congr_right fun _ => by
      rw [Term.evMSB_congr (fun v hv => h v hv i) a hf.1,
        Term.evMSB_congr (fun v hv => h v hv i) b hf.2]
  | .neg f, hf => by simp only [Fml.holdsMSB]; rw [Fml.holdsMSB_congr h f hf]
  | .conj f g, hf => by
    simp only [Fml.holdsMSB]; rw [Fml.holdsMSB_congr h f hf.1, Fml.holdsMSB_congr h g hf.2]

theorem xor_ok {Bv Bc : Nat} {a b : Term} (ha : a.ok Bv Bc) (hb : b.ok Bv Bc) :
    (Term.xor a b).ok Bv Bc := ⟨⟨ha, hb⟩, ⟨ha, hb⟩⟩

theorem expT_ok {Bv Bc : Nat} (T M v : Nat) :
    ∀ j, (∀ j', j' < j → oYk T M j' < Bv) → (expT T M v j).ok Bv Bc
  | 0, _ => Nat.two_pow_pos Bc
  | j + 1, h => ⟨expT_ok T M v j (fun j' hj' => h j' (by omega)), by
      show (if v.testBit j then Term.var (oYk T M j) else .const 0).ok Bv Bc
      split
      · exact h j (by omega)
      · exact Nat.two_pow_pos Bc⟩

theorem oYk_lt (T M K j : Nat) (hj : j ≤ K + 1) : oYk T M j < nL T M + 6 + 6 * K := by
  unfold oYk oB; split
  · omega
  · split <;> omega

theorem steps_ok (T M K : Nat) :
    (allRange K (stepFml T M)).ok (nL T M + 6 + 6 * K) 2 := by
  refine allRange_ok.mpr fun s hs => ?_
  have h1 := oYk_lt T M K (s + 1) (by omega)
  have h2 : oMk T M (s + 1) < nL T M + 6 + 6 * K := by unfold oMk oB; split <;> omega
  have hB : ∀ r, r < 6 → oB T M s + r < nL T M + 6 + 6 * K := fun r hr => by unfold oB; omega
  have hN : ∀ r, r < 6 → nL T M + r < nL T M + 6 + 6 * K := fun r hr => by omega
  have two : 0 < 2 ^ 2 := Nat.two_pow_pos 2
  exact ⟨⟨hB 0 (by omega), two⟩, ⟨⟨hB 0 (by omega), hN 0 (by omega), hN 1 (by omega)⟩, two⟩,
    ⟨⟨hB 0 (by omega), show 3 < 2 ^ 2 by decide⟩, two⟩,
    ⟨xor_ok (hB 3 (by omega)) (hB 2 (by omega)), xor_ok (hN 2 (by omega)) (hN 0 (by omega))⟩,
    ⟨hB 1 (by omega), xor_ok h2 h1⟩, xor_ok (hB 4 (by omega)) (hB 0 (by omega)),
    xor_ok (hB 5 (by omega)) h2⟩

theorem Lt_ok (T M K : Nat) : (Lt T M).ok (nL T M + 6 + 6 * K) 2 :=
  xor_ok (show _ < _ by omega) (show _ < _ by omega)

theorem pins_ok (T M K : Nat) (ex : Nat → Nat) (hM : 4 ≤ M) :
    (pinFml T M (K + 2 + 1) ex).ok (nL T M + 6 + 6 * K) 2 := by
  have hE : ∀ j', j' < K + 2 + 1 - 1 → oYk T M j' < nL T M + 6 + 6 * K :=
    fun j' hj' => oYk_lt T M K j' (by omega)
  have hN : ∀ r, r < 6 → nL T M + r < nL T M + 6 + 6 * K := fun r hr => by omega
  have hl : ∀ v, v < 7 + 3 * T + M + M → v < nL T M + 6 + 6 * K := fun v hv => by unfold nL; omega
  exact ⟨⟨hl 0 (by omega), hN 0 (by omega)⟩,
    allRange_ok.mpr fun i hi => ⟨hl _ (by omega), expT_ok _ _ _ _ hE⟩,
    ⟨⟨hN 4 (by omega), expT_ok _ _ _ _ hE⟩, hN 0 (by omega)⟩,
    ⟨⟨hN 4 (by omega), show 1 < 2 ^ 2 by decide⟩, Nat.two_pow_pos 2⟩,
    ⟨xor_ok (hN 4 (by omega)) (hN 5 (by omega)),
      xor_ok (hl _ (by omega)) (hl _ (by omega)), hN 0 (by omega), hN 1 (by omega)⟩,
    allRange_ok.mpr fun u hu => ⟨⟨hl _ (by omega), Lt_ok T M K⟩, hN 0 (by omega)⟩⟩

theorem phi2_okMSB (I : TilingInst) (hI : I.wf) :
    (reduceMSB I).phi2.ok (nL I.T (I.init.length + 4) + 6 + 6 * (2 * I.n)) 2 :=
  ⟨steps_ok _ _ _, pins_ok _ _ (2 * I.n) _ (by omega),
    Fml.ok_trL (Lt_ok _ _ _) _ (Fml.ok_mono (by unfold nL; omega) _
      (phi2_ok I.T (2 * I.n + 3) (I.init.length + 4) I.H I.V I.init (Nat.le_refl _) hI.2))⟩

/-! ### Correctness -/

/-- **MSB-first literals, §2 exponent cap, `FZ` inputs, any rounding, any summation order.** -/
theorem reduction_correct_msb_sec2 (I : TilingInst) (hI : I.wf)
    (R : PaperArith (reduceMSB I).p ((reduceMSB I).E - 1)) (ord : Nat → List Nat)
    (hord : ∀ v, (ord v).Perm (List.range (reduceMSB I).d)) :
    (reduceMSB I).SatMSBSec2Ord R ord ↔ I.Solvable := by
  have hN1 : 1 ≤ 4 ^ I.n := Nat.one_le_pow _ _ (by decide)
  have h22 : 2 ^ (2 * I.n + 2) = 4 * 4 ^ I.n := by
    rw [Nat.pow_add, Nat.pow_mul]; simp [Nat.mul_comm]
  have hK : 2 ^ (2 * I.n) = 4 ^ I.n := by rw [Nat.pow_mul]
  have hWN : 2 ^ I.n ≤ 4 ^ I.n := by
    rw [four_pow]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos I.n)
  have key := main_msb (P := 4 * 4 ^ I.n - 2) (Ea := 2 * I.n + 2) (K := 2 * I.n) (W := 2 ^ I.n)
    (N := 4 ^ I.n) (p0 := 4 ^ I.n + 2 ^ I.n) (δ := 4 * 4 ^ I.n - 2 - (4 ^ I.n + 2 ^ I.n))
    (T := I.T) (M := I.init.length + 4) (d := (reduceMSB I).d) (H := I.H) (V := I.V)
    (init := I.init) (ex := mkExp I.n) R ord hord (by omega) Nat.one_le_two_pow (four_pow I.n) rfl
    rfl (by omega) (by omega) rfl rfl hI.1 hI.2 (by simp [mkExp]) (by simp [mkExp])
    (by simp [mkExp]) (by simp [mkExp]) (mkExp_add4 I.n)
  refine Iff.trans ?_ key
  have hσ : ∀ (xs : Nat → FZ), ∀ v, v < nL I.T (I.init.length + 4) + 6 + 6 * (2 * I.n) → ∀ i,
      (paperNeuronG R (ord v) xs ((reduceMSB I).net.getD v (.constB 0))).word
        (reduceMSB I).p (reduceMSB I).E i =
      (outG R ord xs I.T (I.init.length + 4) v).word (4 * 4 ^ I.n - 2) (2 * I.n + 2 + 1) i := by
    intro xs v hv i
    have : (reduceMSB I).net.getD v (.constB 0) = netG I.T (I.init.length + 4) v := by
      show ((List.range _).map _).getD v _ = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]; rfl
    rw [this]; rfl
  constructor
  · rintro ⟨xs, hwf, -, h2⟩
    exact ⟨xs, hwf, (Fml.holdsMSB_congr (hσ xs) _ (phi2_okMSB I hI)).mp h2⟩
  · rintro ⟨xs, hwf, h2⟩
    exact ⟨xs, hwf, fun _ _ => rfl, (Fml.holdsMSB_congr (hσ xs) _ (phi2_okMSB I hI)).mpr h2⟩

/-! ### Constants, `log₂ p`, size -/

theorem consts_trL (L : Term) (hL : L.consts = []) :
    ∀ t : Term, ∀ c ∈ (Term.trL L t).consts, c = 0
  | .var _ => by simp [Term.trL, Term.consts]
  | .const c => by
    simp only [Term.trL]; split
    · simp [Term.consts]
    · simp [hL]
  | .not t => consts_trL L hL t
  | .and a b => by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact consts_trL L hL a c h
    · exact consts_trL L hL b c h
  | .or a b => by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact consts_trL L hL a c h
    · exact consts_trL L hL b c h

theorem consts_trLF (L : Term) (hL : L.consts = []) :
    ∀ f : Fml, ∀ c ∈ (Fml.trL L f).consts, c = 0
  | .eq a b => by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact consts_trL L hL a c h
    · exact consts_trL L hL b c h
  | .neg f => consts_trLF L hL f
  | .conj f g => by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact consts_trLF L hL f c h
    · exact consts_trLF L hL g c h

/-- Every BV literal of `reduceMSB I` is `0`, `1` or `3`. -/
theorem reduceMSB_consts (I : TilingInst) :
    (reduceMSB I).phi1.allConsts (· ≤ 3) ∧ (reduceMSB I).phi2.allConsts (· ≤ 3) := by
  refine ⟨by simp [Fml.allConsts, reduceMSB, trueF, Fml.consts, Term.consts], ?_⟩
  intro c hc
  simp only [reduceMSB, Fml.consts, List.mem_append] at hc
  rcases hc with hc | hc | hc
  · have := Fml.ok_consts _ (steps_ok I.T (I.init.length + 4) (2 * I.n)) c hc
    simp at this; omega
  · have := Fml.ok_consts _ (pins_ok I.T (I.init.length + 4) (2 * I.n) (mkExp I.n) (by omega)) c hc
    simp at this; omega
  · have := consts_trLF _ (by simp [Lt, Term.xor, Term.consts]) _ c hc; omega

theorem reduceMSB_log2_p (I : TilingInst) : Nat.log2 (reduceMSB I).p ≤ 2 * I.n + 2 := by
  apply log2_le_of_lt
  show 4 * 4 ^ I.n - 2 < 2 ^ (2 * I.n + 2)
  have h22 : 2 ^ (2 * I.n + 2) = 4 * 4 ^ I.n := by
    rw [Nat.pow_add, Nat.pow_mul]; simp [Nat.mul_comm]
  have hN1 : 1 ≤ 4 ^ I.n := Nat.one_le_pow _ _ (by decide)
  omega

theorem Term.nodes_trL {L : Term} (hL : L.nodes ≤ 10) : ∀ t : Term, (Term.trL L t).nodes ≤ 10 * t.nodes
  | .var _ => by simp [Term.trL, Term.nodes]
  | .const _ => by
    simp only [Term.trL]; split
    · simp [Term.nodes]
    · simp only [Term.nodes]; omega
  | .not t => by have := Term.nodes_trL hL t; simp only [Term.trL, Term.nodes]; omega
  | .and a b => by
    have := Term.nodes_trL hL a; have := Term.nodes_trL hL b
    simp only [Term.trL, Term.nodes]; omega
  | .or a b => by
    have := Term.nodes_trL hL a; have := Term.nodes_trL hL b
    simp only [Term.trL, Term.nodes]; omega

theorem Fml.nodes_trL {L : Term} (hL : L.nodes ≤ 10) : ∀ f : Fml, (Fml.trL L f).nodes ≤ 10 * f.nodes
  | .eq a b => by
    have := Term.nodes_trL hL a; have := Term.nodes_trL hL b
    simp only [Fml.trL, Fml.nodes]; omega
  | .neg f => by have := Fml.nodes_trL hL f; simp only [Fml.trL, Fml.nodes]; omega
  | .conj f g => by
    have := Fml.nodes_trL hL f; have := Fml.nodes_trL hL g
    simp only [Fml.trL, Fml.nodes]; omega

theorem expT_nodes (T M v : Nat) : ∀ j, (expT T M v j).nodes ≤ 3 * j + 1
  | 0 => by simp [expT, Term.nodes]
  | j + 1 => by
    have := expT_nodes T M v j
    simp only [expT, Term.nodes]
    split <;> simp only [Term.nodes] <;> omega

/-- Polynomial size: `S = T + |init| + n + 1`. -/
theorem reduceMSB_size (I : TilingInst) (hI : I.wf) :
    (reduceMSB I).phi1.size + (reduceMSB I).phi2.size + (reduceMSB I).net.length ≤
      100000 * (I.T + I.init.length + I.n + 1) ^ 3 ∧
    (reduceMSB I).d ≤ 12 * (I.T + I.init.length + I.n + 1) := by
  generalize hS : I.T + I.init.length + I.n + 1 = S
  have hS1 : 1 ≤ S := by omega
  refine ⟨?_, by simp only [reduceMSB]; omega⟩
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
    (fun u => Fml.eq (.and (.var (u + 1)) (Lt I.T (I.init.length + 4))) (.var (nL I.T (I.init.length + 4))))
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
  have hS3 : S ^ 3 = S * S * S := by simp [Nat.pow_succ]
  have hmul := Nat.mul_le_mul hP hNL
  have h84 : 3000 * (S * S) * (28 * S) = 84000 * (S * S * S) := by
    rw [Nat.mul_mul_mul_comm, Nat.mul_assoc]
  have hlen : (reduceMSB I).net.length = nL I.T (I.init.length + 4) + 6 + 6 * (2 * I.n) := by
    simp [reduceMSB]
  have hp1 : (reduceMSB I).phi1.size = 5 := by
    simp [reduceMSB, trueF, Fml.size, Term.size, Nat.log2_zero]
  have hSSS : S ≤ S * S * S := Nat.le_trans (Nat.le_mul_of_pos_left S hS1)
    (Nat.le_mul_of_pos_right _ hS1)
  rw [hlen, hp1, hS3]
  omega

#print axioms reduction_correct_msb_sec2
#print axioms reduceMSB_consts
#print axioms reduceMSB_log2_p
#print axioms reduceMSB_size

end QFnnReach
