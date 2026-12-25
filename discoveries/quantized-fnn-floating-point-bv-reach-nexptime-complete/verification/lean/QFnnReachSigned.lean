import QFnnReachMSB

/-!
# Signed §2 exponents and biased / unsigned-extended exponent encodings

The §2 float set of arXiv:2605.29537 has signed exponents
`-(2^(E-1) - 2) ≤ e ≤ 2^(E-1) - 1` plus an arithmetic zero (`FZS`). A word encoding fixes how an
exponent is written into the `E` exponent bits of the §5 word (`ExpEnc`):
* `UnsignedExtEnc`: `code n = n` for `0 ≤ n < 2^(E-1)`, negative exponents get codes `≥ 2^(E-1)`
  (sign-magnitude, two's complement, ...);
* `biasedEnc E c`: `code e = e + (2^(E-1) - c)`, `c = 2` (the §2 minimum is code `0`) or `c = 1`
  (IEEE-754 bias).

`SignedArith` is an arbitrary *operand-level* arithmetic: `add x y`, `mul x y`, `quant c` must
return the exact result when it is a representable §2 value (including negative exponents and
zero) and are completely arbitrary otherwise (no closure, monotonicity or value-level assumption).

Values are compared through the exact scaled integer `scaledVal = 2^(p + shiftE E) · value`.
A *chart* `chartF E o w` (`w : Flt`) is the signed float with exponent `w.e - o`; on a chart,
exact arithmetic is `val`-arithmetic on `w` (`sv_chart`, `SV_scale`).
-/

namespace QFnnReach

/-! ## 1. The signed float model -/

inductive FZS
  | zero
  | flt (s : Bool) (e : Int) (k : Nat)
deriving DecidableEq

def shiftE (E : Nat) : Nat := 2 ^ (E - 1) - 2

def FZS.wf (p E : Nat) : FZS → Prop
  | .zero => True
  | .flt _ e k => -(2 ^ (E - 1) - 2 : Int) ≤ e ∧ e < (2 ^ (E - 1) : Int) ∧ k < 2 ^ p

/-- `2^(p + shiftE E)` times the real value. -/
def FZS.scaledVal (p E : Nat) : FZS → Int
  | .zero => 0
  | .flt s e k => (if s then -1 else 1) * ((2 ^ p + k : Nat) : Int) *
      (2 ^ (e + (shiftE E : Int)).toNat : Int)

def reluS : FZS → FZS
  | .zero => .zero
  | .flt true _ _ => .zero
  | .flt false e k => .flt false e k

/-- Any arithmetic that returns the exact result whenever it is a representable §2 value. -/
structure SignedArith (p E : Nat) where
  add : FZS → FZS → FZS
  mul : FZS → FZS → FZS
  quant : Int → FZS
  add_exact : ∀ x y z : FZS, x.wf p E → y.wf p E → z.wf p E →
    x.scaledVal p E + y.scaledVal p E = z.scaledVal p E → add x y = z
  mul_exact : ∀ x y z : FZS, x.wf p E → y.wf p E → z.wf p E →
    x.scaledVal p E * y.scaledVal p E = z.scaledVal p E * (2 ^ (p + shiftE E) : Int) → mul x y = z
  quant_exact : ∀ (c : Int) (z : FZS), z.wf p E →
    z.scaledVal p E = c * (2 ^ (p + shiftE E) : Int) → quant c = z

/-- Paper neuron: `relu((fold over L of acc + r(w_j)·x_j from r(0)) + r(b))`. -/
def SignedArith.neuron {p E : Nat} (R : SignedArith p E) (L : List Nat) (wt : Nat → Int)
    (b : Int) (xs : Nat → FZS) : FZS :=
  reluS (R.add (L.foldl (fun acc j => R.add acc (R.mul (R.quant (wt j)) (xs j))) (R.quant 0))
    (R.quant b))

def paperNeuronS {p E : Nat} (R : SignedArith p E) (L : List Nat) (nu : Neuron) (xs : Nat → FZS) :
    FZS := R.neuron L nu.wt nu.bias xs

def paperNeuronGS {p E : Nat} (R : SignedArith p E) (L : List Nat) (nr : NeuronG)
    (xs : Nat → FZS) : FZS := R.neuron L nr.wt nr.bias xs

theorem paperNeuronS_ofN {p E : Nat} (R : SignedArith p E) (L : List Nat) (nu : Neuron)
    (xs : Nat → FZS) : paperNeuronS R L nu xs = paperNeuronGS R L (ofN nu) xs := by
  cases nu <;> rfl

/-! ## 2. Exponent encodings and words -/

structure ExpEnc (E : Nat) where
  code : Int → Nat
  code_lt : ∀ e, -(2 ^ (E - 1) - 2 : Int) ≤ e → e < (2 ^ (E - 1) : Int) → code e < 2 ^ E
  code_inj : ∀ e1 e2, -(2 ^ (E - 1) - 2 : Int) ≤ e1 → e1 < (2 ^ (E - 1) : Int) →
    -(2 ^ (E - 1) - 2 : Int) ≤ e2 → e2 < (2 ^ (E - 1) : Int) → code e1 = code e2 → e1 = e2

/-- The §5 word `s, e_0..e_{E-1}, m_1..m_p` with exponent field `code e`; zero is all-zero. -/
def FZS.word (p E : Nat) (enc : ExpEnc E) : FZS → Nat → Bool
  | .zero => fun _ => false
  | .flt s e k => bit p E ⟨s, enc.code e, k⟩

/-- §5 unsigned extension: `code n = n` on `[0, 2^(E-1))`, negative exponents above. -/
structure UnsignedExtEnc (E : Nat) extends ExpEnc E where
  nonneg_eq : ∀ n : Nat, n < 2 ^ (E - 1) → code n = n
  neg_ge : ∀ e : Int, -(2 ^ (E - 1) - 2 : Int) ≤ e → e < 0 → 2 ^ (E - 1) ≤ code e

theorem ipow2 (n : Nat) : (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := by
  rw [Int.natCast_pow]; rfl

theorem two_le_H {E : Nat} (hE : 2 ≤ E) : 2 ≤ 2 ^ (E - 1) := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ E - 1 by omega); simpa using this

theorem two_pow_E {E : Nat} (hE : 2 ≤ E) : 2 ^ E = 2 * 2 ^ (E - 1) := by
  rw [← Nat.pow_succ']; congr 1; omega

/-- Biased encoding `code e = e + (2^(E-1) - c)`; `c = 2`: §2 minimum, `c = 1`: IEEE-754. -/
def biasedEnc (E c : Nat) (hE : 2 ≤ E) (hc : c = 1 ∨ c = 2) : ExpEnc E where
  code e := (e + (2 ^ (E - 1) - c : Int)).toNat
  code_lt := by
    intro e h1 h2
    have := two_le_H hE
    have h3 := two_pow_E hE
    simp only [ipow2] at h1 h2 ⊢
    omega
  code_inj := by
    intro e1 e2 h1 h2 h3 h4 h
    have := two_le_H hE
    simp only [ipow2] at h1 h2 h3 h4 h
    omega

def wF {E : Nat} (enc : ExpEnc E) : FZS → Flt
  | .zero => ⟨false, 0, 0⟩
  | .flt s e k => ⟨s, enc.code e, k⟩

theorem word_wF (p E : Nat) (enc : ExpEnc E) (x : FZS) (i : Nat) :
    x.word p E enc i = bit p E (wF enc x) i := by
  cases x with
  | flt s e k => rfl
  | zero =>
    simp only [FZS.word, wF, bit, Nat.zero_testBit]
    split <;> (try split) <;> (try split) <;> rfl

theorem flt_wf_iff {p E : Nat} (hE : 2 ≤ E) (s : Bool) (e : Int) (k : Nat) :
    (FZS.flt s e k).wf p E ↔
      -((shiftE E : Nat) : Int) ≤ e ∧ e < ((2 ^ (E - 1) : Nat) : Int) ∧ k < 2 ^ p := by
  have h2 := two_le_H hE
  have hc : ((shiftE E : Nat) : Int) = ((2 ^ (E - 1) : Nat) : Int) - 2 := by unfold shiftE; omega
  simp only [FZS.wf, ipow2, hc]

theorem wF_wf {p E : Nat} (enc : ExpEnc E) {x : FZS} (hx : x.wf p E) : (wF enc x).wf p E := by
  cases x with
  | zero => exact ⟨Nat.two_pow_pos E, Nat.two_pow_pos p⟩
  | flt s e k => exact ⟨enc.code_lt e hx.1 hx.2.1, hx.2.2⟩

theorem nat_inR {E : Nat} (hE : 2 ≤ E) (t : Nat) (ht : t < 2 ^ (E - 1)) :
    -(2 ^ (E - 1) - 2 : Int) ≤ (t : Int) ∧ (t : Int) < (2 ^ (E - 1) : Int) := by
  have := two_le_H hE
  simp only [ipow2]; omega

/-! ## 3. Charts: exact arithmetic is `val`-arithmetic -/

/-- The signed float with sign `w.s`, exponent `w.e - o`, mantissa `w.k`. -/
def chartF (_E o : Nat) (w : Flt) : FZS := .flt w.s ((w.e : Int) - (o : Int)) w.k

/-- `w` is a positive representable point of chart `o`. -/
def Ch (p E o : Nat) (w : Flt) : Prop :=
  w.s = false ∧ o ≤ w.e + shiftE E ∧ w.e < 2 ^ (E - 1) + o ∧ w.k < 2 ^ p

def SV (p E o : Nat) (w : Flt) : Nat := (2 ^ p + w.k) * 2 ^ (w.e + shiftE E - o)

theorem Ch.wf {p E o : Nat} (hE : 2 ≤ E) {w : Flt} (h : Ch p E o w) : (chartF E o w).wf p E := by
  unfold chartF
  rw [flt_wf_iff hE]
  obtain ⟨-, h1, h2, h3⟩ := h
  exact ⟨by omega, by omega, h3⟩

theorem sv_chart {p E o : Nat} {w : Flt} (hs : w.s = false) (h : o ≤ w.e + shiftE E) :
    (chartF E o w).scaledVal p E = ((SV p E o w : Nat) : Int) := by
  have ht : ((w.e : Int) - (o : Int) + (shiftE E : Int)).toNat = w.e + shiftE E - o := by omega
  simp only [chartF, FZS.scaledVal, hs, ht, SV]
  simp

theorem SV_scale (p E o : Nat) (w : Flt) (h : o ≤ w.e + shiftE E) :
    2 ^ o * SV p E o w = val p w * 2 ^ shiftE E := by
  have e : 2 ^ o * 2 ^ (w.e + shiftE E - o) = 2 ^ w.e * 2 ^ shiftE E := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  unfold SV val
  rw [Nat.mul_left_comm, e]
  ac_rfl

theorem sv_add_ch {p E o : Nat} {x y z : Flt} (hx : Ch p E o x) (hy : Ch p E o y) (hz : Ch p E o z)
    (hv : val p z = val p x + val p y) :
    (chartF E o x).scaledVal p E + (chartF E o y).scaledVal p E = (chartF E o z).scaledVal p E := by
  rw [sv_chart hx.1 hx.2.1, sv_chart hy.1 hy.2.1, sv_chart hz.1 hz.2.1]
  have : SV p E o x + SV p E o y = SV p E o z := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos o)
    rw [Nat.mul_add, SV_scale p E o x hx.2.1, SV_scale p E o y hy.2.1, SV_scale p E o z hz.2.1, hv,
      Nat.add_mul]
  exact_mod_cast this

section Exact
variable {p E : Nat} (R : SignedArith p E)

theorem chart_relu {o : Nat} {w : Flt} (hs : w.s = false) : reluS (chartF E o w) = chartF E o w := by
  unfold chartF; rw [hs]; rfl

theorem add_ch (hE : 2 ≤ E) {o : Nat} {x y z : Flt} (hx : Ch p E o x) (hy : Ch p E o y)
    (hz : Ch p E o z) (hv : val p z = val p x + val p y) :
    R.add (chartF E o x) (chartF E o y) = chartF E o z :=
  R.add_exact _ _ _ (hx.wf hE) (hy.wf hE) (hz.wf hE) (sv_add_ch hx hy hz hv)

theorem quant_ch (hE : 2 ≤ E) {o : Nat} {q : Flt} (b : Nat) (hq : Ch p E o q)
    (hv : val p q = b * 2 ^ (p + o)) : R.quant (b : Int) = chartF E o q := by
  apply R.quant_exact _ _ (hq.wf hE)
  rw [sv_chart hq.1 hq.2.1, ipow2]
  have : SV p E o q = b * 2 ^ (p + shiftE E) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos o)
    rw [SV_scale p E o q hq.2.1, hv, Nat.pow_add, Nat.pow_add]; ac_rfl
  rw [this]; exact Int.natCast_mul _ _

theorem mul_ch (hE : 2 ≤ E) {oq o : Nat} {q y z : Flt} (hq : Ch p E oq q) (hy : Ch p E o y)
    (hz : Ch p E o z) (hv : val p q * val p y = val p z * 2 ^ (p + oq)) :
    R.mul (chartF E oq q) (chartF E o y) = chartF E o z := by
  apply R.mul_exact _ _ _ (hq.wf hE) (hy.wf hE) (hz.wf hE)
  rw [sv_chart hq.1 hq.2.1, sv_chart hy.1 hy.2.1, sv_chart hz.1 hz.2.1, ipow2]
  have h1 := SV_scale p E oq q hq.2.1
  have h2 := SV_scale p E o y hy.2.1
  have h3 := SV_scale p E o z hz.2.1
  have : SV p E oq q * SV p E o y = SV p E o z * 2 ^ (p + shiftE E) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.two_pow_pos oq) (Nat.two_pow_pos o))
    calc 2 ^ oq * 2 ^ o * (SV p E oq q * SV p E o y)
        = (2 ^ oq * SV p E oq q) * (2 ^ o * SV p E o y) := by ac_rfl
      _ = val p q * val p y * (2 ^ shiftE E * 2 ^ shiftE E) := by rw [h1, h2]; ac_rfl
      _ = val p z * 2 ^ (p + oq) * (2 ^ shiftE E * 2 ^ shiftE E) := by rw [hv]
      _ = 2 ^ oq * (2 ^ o * SV p E o z) * 2 ^ (p + shiftE E) := by
        rw [h3, Nat.pow_add, Nat.pow_add]; ac_rfl
      _ = 2 ^ oq * 2 ^ o * (SV p E o z * 2 ^ (p + shiftE E)) := by ac_rfl
  exact_mod_cast this

theorem quant_zero_S : R.quant 0 = .zero :=
  R.quant_exact 0 .zero trivial (by simp [FZS.scaledVal])

theorem mul_zero_S {x : FZS} (hx : x.wf p E) : R.mul .zero x = .zero :=
  R.mul_exact _ _ _ trivial hx trivial (by simp [FZS.scaledVal])

theorem zero_add_S {x : FZS} (hx : x.wf p E) : R.add .zero x = x :=
  R.add_exact _ _ _ trivial hx hx (by simp [FZS.scaledVal])

theorem add_zero_S {x : FZS} (hx : x.wf p E) : R.add x .zero = x :=
  R.add_exact _ _ _ hx trivial hx (by simp [FZS.scaledVal])

def oneF : Flt := ⟨false, 0, 0⟩

theorem ch_one (hE : 2 ≤ E) : Ch p E 0 oneF :=
  ⟨rfl, Nat.zero_le _, by have := two_le_H hE; simp [oneF]; omega, Nat.two_pow_pos p⟩

theorem quant_one_S (hE : 2 ≤ E) : R.quant 1 = chartF E 0 oneF :=
  quant_ch R hE 1 (ch_one hE) (by simp [val, oneF])

theorem mul_one_S (hE : 2 ≤ E) {x : FZS} (hx : x.wf p E) : R.mul (chartF E 0 oneF) x = x := by
  apply R.mul_exact _ _ _ ((ch_one hE).wf hE) hx hx
  rw [sv_chart rfl (Nat.zero_le _), ipow2, Int.mul_comm]
  congr 2
  simp [SV, oneF, Nat.pow_add]

end Exact

/-! ## 4. Exact evaluation of signed neurons -/

theorem fold_two_mem {α : Type} (stp : α → Nat → α) (g : Bool → Bool → α) (v w : Nat) :
    ∀ L : List Nat, L.Nodup →
    (∀ a b j, j ∈ L → (j = v → a = false) → (j = w → b = false) →
      stp (g a b) j = g (a || decide (j = v)) (b || decide (j = w))) →
    ∀ a b, (a = true → v ∉ L) → (b = true → w ∉ L) →
      L.foldl stp (g a b) = g (a || decide (v ∈ L)) (b || decide (w ∈ L)) := by
  intro L
  induction L with
  | nil => intro _ _ a b _ _; simp
  | cons j L ih =>
    intro hnd hs a b ha hb
    have hjL : j ∉ L := (List.nodup_cons.mp hnd).1
    rw [List.foldl_cons, hs a b j (List.mem_cons_self ..) (fun h => by cases a <;> simp_all)
      (fun h => by cases b <;> simp_all)]
    rw [ih (List.nodup_cons.mp hnd).2 (fun a b j hj => hs a b j (List.mem_cons_of_mem _ hj)) _ _
      (fun h => by cases a <;> simp_all) (fun h => by cases b <;> simp_all)]
    congr 1
    · cases a <;> by_cases hv : v = j <;> simp_all [eq_comm]
    · cases b <;> by_cases hw : w = j <;> simp_all [eq_comm]

section Neurons
variable {p E : Nat} (R : SignedArith p E)

theorem neuron_exact (L : List Nat) (hL : L.Nodup) (xs : Nat → FZS) (wt : Nat → Int) (b : Int)
    (u v : Nat) (huv : u ≠ v) (hu : u ∈ L) (hv : v ∈ L)
    (hz : ∀ j ∈ L, j ≠ u → j ≠ v → wt j = 0 ∧ (xs j).wf p E)
    (A B C D : FZS) (hA : A.wf p E) (hB : B.wf p E) (hC : C.wf p E) (hD : D.wf p E)
    (hQ : (R.quant b).wf p E)
    (eA : R.mul (R.quant (wt u)) (xs u) = A) (eB : R.mul (R.quant (wt v)) (xs v) = B)
    (eC : A.scaledVal p E + B.scaledVal p E = C.scaledVal p E)
    (eD : C.scaledVal p E + (R.quant b).scaledVal p E = D.scaledVal p E) :
    R.neuron L wt b xs = reluS D := by
  let g : Bool → Bool → FZS := fun a b => match a, b with
    | false, false => .zero
    | true, false => A
    | false, true => B
    | true, true => C
  have gwf : ∀ a b, (g a b).wf p E := by
    intro a b; cases a <;> cases b
    · trivial
    · exact hB
    · exact hA
    · exact hC
  let stp := fun acc j => R.add acc (R.mul (R.quant (wt j)) (xs j))
  have key := fold_two_mem stp g u v L hL (by
    intro a b' j hj ha hb
    by_cases hj1 : j = u
    · subst hj1
      rw [ha rfl]
      show R.add (g false b') (R.mul (R.quant (wt j)) (xs j)) = _
      rw [eA]
      cases b'
      · simp only [g, decide_true, Bool.or_true, Bool.or_false, decide_eq_false huv]
        exact zero_add_S R hA
      · simp only [g, decide_true, Bool.or_true, Bool.true_or]
        exact R.add_exact _ _ _ hB hA hC (by rw [← eC, Int.add_comm])
    · by_cases hj2 : j = v
      · subst hj2
        rw [hb rfl]
        show R.add (g a false) (R.mul (R.quant (wt j)) (xs j)) = _
        rw [eB]
        cases a
        · simp only [g, decide_true, Bool.or_true, Bool.or_false, decide_eq_false hj1]
          exact zero_add_S R hB
        · simp only [g, decide_true, Bool.or_true, Bool.true_or]
          exact R.add_exact _ _ _ hA hB hC eC
      · obtain ⟨hw0, hxw⟩ := hz j hj hj1 hj2
        show R.add (g a b') (R.mul (R.quant (wt j)) (xs j)) = _
        rw [hw0, quant_zero_S, mul_zero_S R hxw, add_zero_S R (gwf a b')]
        simp [hj1, hj2]) false false (by simp) (by simp)
  unfold SignedArith.neuron
  rw [quant_zero_S]
  change reluS (R.add (L.foldl stp (g false false)) (R.quant b)) = _
  rw [key]
  simp only [g, hu, hv, decide_true, Bool.or_true]
  rw [R.add_exact _ _ _ hC hQ hD eD]



variable (hE : 2 ≤ E) {d : Nat} {L : List Nat} (hL : L.Perm (List.range d)) (hd : 2 ≤ d)
  (xs : Nat → FZS) (hxw : ∀ j, j < d → (xs j).wf p E)
include hE hL hd hxw

omit hE in
theorem nS_one (u : Nat) (hu : u < d) (wt : Nat → Int) (b : Int) (hz : ∀ j, j ≠ u → wt j = 0)
    (A D : FZS) (hA : A.wf p E) (hD : D.wf p E) (hQ : (R.quant b).wf p E)
    (eA : R.mul (R.quant (wt u)) (xs u) = A)
    (eD : A.scaledVal p E + (R.quant b).scaledVal p E = D.scaledVal p E) :
    R.neuron L wt b xs = reluS D := by
  have ho : oth u ≠ u := by unfold oth; split <;> omega
  have hod : oth u < d := by unfold oth; split <;> omega
  refine neuron_exact R L (hL.nodup_iff.mpr List.nodup_range) xs wt b u (oth u) (Ne.symm ho)
    (hL.mem_iff.mpr (List.mem_range.mpr hu)) (hL.mem_iff.mpr (List.mem_range.mpr hod))
    (fun j hj h _ => ⟨hz j h, hxw j (List.mem_range.mp (hL.mem_iff.mp hj))⟩)
    A .zero A D hA trivial hA hD hQ eA ?_ (by simp [FZS.scaledVal]) eD
  rw [hz _ ho, quant_zero_S, mul_zero_S R (hxw _ hod)]

theorem gS_copy (u : Nat) (hu : u < d) : paperNeuronGS R L (.copy u) xs = reluS (xs u) := by
  refine nS_one R hL hd xs hxw u hu _ _ (fun j h => by simp [NeuronG.wt, h]) (xs u) (xs u)
    (hxw u hu) (hxw u hu) (by rw [show (NeuronG.copy u).bias = 0 from rfl, quant_zero_S]; trivial)
    ?_ (by simp [NeuronG.bias, quant_zero_S, FZS.scaledVal])
  rw [show (NeuronG.copy u).wt u = 1 by simp [NeuronG.wt], quant_one_S R hE, mul_one_S R hE (hxw u hu)]

theorem gS_const {o : Nat} (b : Nat) (q : Flt) (hq : Ch p E o q) (hv : val p q = b * 2 ^ (p + o)) :
    paperNeuronGS R L (.constB b) xs = chartF E o q := by
  have hQ := quant_ch R hE b hq hv
  unfold paperNeuronGS; rw [nS_one R hL hd xs hxw 0 (by omega) (NeuronG.constB (b : Int)).wt (NeuronG.constB (b : Int)).bias
    (fun _ _ => rfl) .zero (chartF E o q) trivial
    (hq.wf hE) (by rw [show (NeuronG.constB (b : Int)).bias = b from rfl, hQ]; exact hq.wf hE)
    (by rw [show (NeuronG.constB (b : Int)).wt 0 = 0 from rfl, quant_zero_S, mul_zero_S R (hxw 0 (by omega))])
    (by rw [show (NeuronG.constB (b : Int)).bias = b from rfl, hQ]; simp [FZS.scaledVal])]
  exact chart_relu hq.1

theorem gS_scale {oq o : Nat} (w u : Nat) (hu : u < d) (q y z : Flt) (hy : xs u = chartF E o y)
    (hq : Ch p E oq q) (hqv : val p q = w * 2 ^ (p + oq)) (hyc : Ch p E o y) (hzc : Ch p E o z)
    (hv : val p q * val p y = val p z * 2 ^ (p + oq)) :
    paperNeuronGS R L (.scale w u) xs = chartF E o z := by
  unfold paperNeuronGS; rw [nS_one R hL hd xs hxw u hu _ _ (fun j h => by simp [NeuronG.wt, h]) (chartF E o z)
    (chartF E o z) (hzc.wf hE) (hzc.wf hE)
    (by rw [show (NeuronG.scale (w : Int) u).bias = 0 from rfl, quant_zero_S]; trivial)
    (by rw [show (NeuronG.scale (w : Int) u).wt u = (w : Int) by simp [NeuronG.wt],
          quant_ch R hE w hq hqv, hy, mul_ch R hE hq hyc hzc hv])
    (by simp [NeuronG.bias, quant_zero_S, FZS.scaledVal])]
  exact chart_relu hzc.1

theorem gS_addB {o : Nat} (b u : Nat) (hu : u < d) (q y z : Flt) (hy : xs u = chartF E o y)
    (hq : Ch p E o q) (hqv : val p q = b * 2 ^ (p + o)) (hyc : Ch p E o y) (hzc : Ch p E o z)
    (hv : val p z = val p y + val p q) :
    paperNeuronGS R L (.addB u b) xs = chartF E o z := by
  have hQ := quant_ch R hE b hq hqv
  unfold paperNeuronGS; rw [nS_one R hL hd xs hxw u hu _ _ (fun j h => by simp [NeuronG.wt, h]) (chartF E o y)
    (chartF E o z) (hyc.wf hE) (hzc.wf hE)
    (by rw [show (NeuronG.addB u (b : Int)).bias = b from rfl, hQ]; exact hq.wf hE)
    (by rw [show (NeuronG.addB u (b : Int)).wt u = 1 by simp [NeuronG.wt], quant_one_S R hE, hy,
          mul_one_S R hE (hyc.wf hE)])
    (by rw [show (NeuronG.addB u (b : Int)).bias = b from rfl, hQ]; exact sv_add_ch hyc hq hzc hv)]
  exact chart_relu hzc.1

omit hd in
theorem gS_add {o : Nat} (u v : Nat) (huv : u ≠ v) (hu : u < d) (hv : v < d) (y y' z : Flt)
    (hy : xs u = chartF E o y) (hy' : xs v = chartF E o y') (hyc : Ch p E o y) (hyc' : Ch p E o y')
    (hzc : Ch p E o z) (hval : val p z = val p y + val p y') :
    paperNeuronGS R L (.add u v) xs = chartF E o z := by
  unfold paperNeuronGS; rw [neuron_exact R L (hL.nodup_iff.mpr List.nodup_range) xs _ _ u v huv
    (hL.mem_iff.mpr (List.mem_range.mpr hu)) (hL.mem_iff.mpr (List.mem_range.mpr hv))
    (fun j hj h1 h2 => ⟨by simp [NeuronG.wt, h1, h2], hxw j (List.mem_range.mp (hL.mem_iff.mp hj))⟩)
    (chartF E o y) (chartF E o y') (chartF E o z) (chartF E o z) (hyc.wf hE) (hyc'.wf hE)
    (hzc.wf hE) (hzc.wf hE)
    (by rw [show (NeuronG.add u v).bias = 0 from rfl, quant_zero_S]; trivial)
    (by rw [show (NeuronG.add u v).wt u = 1 by simp [NeuronG.wt, huv], quant_one_S R hE, hy,
          mul_one_S R hE (hyc.wf hE)])
    (by rw [show (NeuronG.add u v).wt v = 1 by simp [NeuronG.wt, Ne.symm huv], quant_one_S R hE, hy',
          mul_one_S R hE (hyc'.wf hE)])
    (sv_add_ch hyc hyc' hzc hval)
    (by simp [NeuronG.bias, quant_zero_S, FZS.scaledVal])]
  exact chart_relu hzc.1

end Neurons


/-! ## 5. LSB-first literals: `reduceZ` (unsigned-extended) and `reduceZBiased` -/

def paperOutputsS {p E : Nat} (R : SignedArith p E) (ord : Nat → List Nat) (net : List Neuron)
    (xs : Nat → FZS) (v : Nat) : FZS :=
  match net[v]? with
  | some nu => paperNeuronS R (ord v) nu xs
  | none => .zero

/-- `Reach(F, BV)` over the signed §2 domain, word encoding `enc`, arithmetic `R`, column
orders `ord`, LSB-first literals (`Fml.holds`). -/
def Inst.SatSignedLSB (I : Inst) (enc : ExpEnc I.E) (R : SignedArith I.p I.E)
    (ord : Nat → List Nat) : Prop :=
  ∃ xs : Nat → FZS, (∀ v, v < I.d → (xs v).wf I.p I.E) ∧
    I.phi1.holds (1 + I.E + I.p) (fun v i => (xs v).word I.p I.E enc i) ∧
    I.phi2.holds (1 + I.E + I.p) (fun v i => (paperOutputsS R ord I.net xs v).word I.p I.E enc i)

/-- `phi1FZ` with every pinned exponent code offset by `o` (`o = 0` is `phi1FZ`). -/
def phi1FB (T M E : Nat) (ex : Nat → Nat) (o : Nat) : Fml :=
  .conj (.eq (.var 0) (.const (2 * (1 + o))))
    (.conj (allRange (6 + 3 * T)
        (fun u => .eq (.and (.var (u + 1)) (.const (LOW E))) (.const (2 * (1 + o)))))
      (allRange M (fun i => .eq (.var (7 + 3 * T + i)) (.const (2 * (ex i + 1 + o))))))

theorem phi1FB_zero (T M E : Nat) (ex : Nat → Nat) : phi1FB T M E ex 0 = phi1FZ T M E ex := rfl

/-- `reduceZ` with every input exponent pin `2 e_v` replaced by `2 (e_v + B)`,
`B = 2^(E-1) - c` (`c = 2`: §2-minimum bias, `c = 1`: IEEE-754 bias). -/
def reduceZBiased (c : Nat) (I : TilingInst) : Inst where
  p := 4 ^ I.n + 2 ^ I.n
  E := 2 * I.n + 3
  d := 7 + 3 * I.T + (I.init.length + 4)
  phi1 := phi1FB I.T (I.init.length + 4) (2 * I.n + 3) (mkExp I.n) (2 ^ (2 * I.n + 2) - c)
  net := netL I.T (I.init.length + 4)
  phi2 := phi2F I.T (2 * I.n + 3) (7 + 3 * I.T + (I.init.length + 4))
            (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4)) I.H I.V I.init

def lowr (m : Nat) (x : Flt) : Flt := ⟨x.s, x.e - m, x.k⟩

theorem bit_lowr (p E m : Nat) (x : Flt) (i : Nat) (hi : E < i) :
    bit p E (lowr m x) i = bit p E x i := by
  unfold bit lowr; simp [show i ≠ 0 by omega, show ¬ i ≤ E by omega]

def toF : FZS → Flt
  | .zero => ⟨false, 0, 0⟩
  | .flt s e k => ⟨s, e.toNat, k⟩

theorem toF_chart0 (E : Nat) (w : Flt) : toF (chartF E 0 w) = w := by
  cases w; simp [toF, chartF]

theorem wF_chart0 {E o : Nat} (enc : ExpEnc E) (w : Flt) (h : enc.code (w.e : Int) = w.e + o) :
    wF enc (chartF E 0 w) = ⟨w.s, w.e + o, w.k⟩ := by
  simp [wF, chartF, h]

theorem pinS_iff {p E o t : Nat} (enc : ExpEnc E) (hE : 2 ≤ E) {x : FZS} (hx : x.wf p E)
    (ht1 : 1 ≤ t) (htH : t < 2 ^ (E - 1)) (hcode : enc.code (t : Int) = t + o)
    (hlt : t + o < 2 ^ E) :
    (∀ i, i < 1 + E + p → x.word p E enc i = (2 * (t + o)).testBit i) ↔
      x = chartF E 0 ⟨false, t, 0⟩ := by
  simp only [word_wF]
  rw [pin_iff (wF_wf enc hx) hlt]
  constructor
  · intro h
    cases x with
    | zero => simp [wF] at h; omega
    | flt s e k =>
      simp only [wF, Flt.mk.injEq] at h
      obtain ⟨hs, hc, hk⟩ := h
      have hr := nat_inR hE t htH
      have := enc.code_inj e t hx.1 hx.2.1 hr.1 hr.2 (by rw [hc, hcode])
      subst hs hk; simp [chartF, this]
  · rintro rfl; rw [wF_chart0 enc ⟨false, t, 0⟩ hcode]

theorem freeS_iff {p E o t : Nat} (enc : ExpEnc E) (hE : 2 ≤ E) {x : FZS} (hx : x.wf p E)
    (ht1 : 1 ≤ t) (htH : t < 2 ^ (E - 1)) (hcode : enc.code (t : Int) = t + o) (hlt : t + o < 2 ^ E) :
    (∀ i, i < 1 + E + p → (x.word p E enc i && (LOW E).testBit i) = (2 * (t + o)).testBit i) ↔
      ∃ k, x = chartF E 0 ⟨false, t, k⟩ := by
  have hw := wF_wf enc hx
  have hx'w : (sx (wF enc x)).wf p E := ⟨hw.1, Nat.two_pow_pos p⟩
  have hpt : ∀ i, (x.word p E enc i && (LOW E).testBit i) = bit p E (sx (wF enc x)) i := by
    intro i
    rw [word_wF, testBit_LOW]
    unfold bit
    by_cases h0 : i = 0
    · rw [ifP h0, ifP h0, decide_eq_true (by omega : i < E + 1), Bool.and_true]; rfl
    · by_cases hE' : i ≤ E
      · rw [ifN h0, ifP hE', ifN h0, ifP hE', decide_eq_true (by omega : i < E + 1), Bool.and_true]
        rfl
      · rw [ifN h0, ifN hE', ifN h0, ifN hE', decide_eq_false (by omega : ¬ i < E + 1),
          Bool.and_false]
        split <;> simp [sx]
  simp only [hpt]
  rw [pin_iff hx'w hlt]
  constructor
  · intro h
    cases x with
    | zero => simp [sx, wF] at h; omega
    | flt s e k =>
      simp only [sx, wF, Flt.mk.injEq] at h
      obtain ⟨hs, hc, -⟩ := h
      have hr := nat_inR hE t htH
      have := enc.code_inj e t hx.1 hx.2.1 hr.1 hr.2 (by rw [hc, hcode])
      subst hs; exact ⟨k, by simp [chartF, this]⟩
  · rintro ⟨k, rfl⟩
    rw [wF_chart0 enc ⟨false, t, k⟩ hcode]; rfl

theorem phi1S_iff {p E T M o : Nat} {ex : Nat → Nat} (enc : ExpEnc E) (hE : 2 ≤ E)
    (xs : Nat → FZS) (hwf : ∀ v, v < 7 + 3 * T + M → (xs v).wf p E)
    (hc : ∀ t, 1 ≤ t → t ≤ p + 1 → t < 2 ^ (E - 1) ∧ enc.code (t : Int) = t + o ∧ t + o < 2 ^ E)
    (hex : ∀ i, i < M → ex i ≤ p) :
    (phi1FB T M E ex o).holds (1 + E + p) (fun v i => (xs v).word p E enc i) ↔
      (xs 0 = chartF E 0 ⟨false, 1, 0⟩ ∧
        (∀ u, u < 6 + 3 * T → ∃ k, xs (u + 1) = chartF E 0 ⟨false, 1, k⟩) ∧
        ∀ i, i < M → xs (7 + 3 * T + i) = chartF E 0 ⟨false, ex i + 1, 0⟩) := by
  have h1 := hc 1 (Nat.le_refl 1) (by omega)
  simp only [phi1FB, Fml.holds, holds_allRange, Term.ev]
  apply and_congr
  · exact pinS_iff enc hE (hwf 0 (by omega)) (Nat.le_refl 1) h1.1 h1.2.1 h1.2.2
  apply and_congr
  · exact forall_congr' fun u => imp_congr_right fun _ =>
      freeS_iff enc hE (hwf (u + 1) (by omega)) (Nat.le_refl 1) h1.1 h1.2.1 h1.2.2
  · exact forall_congr' fun i => imp_congr_right fun hi => by
      have h := hc (ex i + 1) (by omega) (by have := hex i hi; omega)
      exact pinS_iff enc hE (hwf _ (by omega)) (by omega) h.1 h.2.1 h.2.2

/-- Every neuron of `netL`, read through `lowr (o + 1) ∘ wF`, is realised by some `Arith` at
the halved inputs `ys` (exact on representable results). -/
theorem lsb_hout {p E T M o : Nat} (enc : ExpEnc E) (hE : 2 ≤ E) (R : SignedArith p E)
    (ord : Nat → List Nat) (hM : 2 ≤ M) (hord : ∀ v, (ord v).Perm (List.range (7 + 3 * T + M)))
    (hpH : p + 1 < 2 ^ (E - 1))
    (hcode : ∀ t, 1 ≤ t → t ≤ p + 1 → enc.code (t : Int) = t + o)
    (ys : Nat → Flt) (xs : Nat → FZS)
    (hwf : ∀ v, v < 7 + 3 * T + M → (ys v).wf p E)
    (hsgn : ∀ v, v < 7 + 3 * T + M → (ys v).s = false)
    (hlo : ∀ v, v < 7 + 3 * T → (ys v).e = 0)
    (hhi : ∀ v, 7 + 3 * T ≤ v → v < 7 + 3 * T + M →
      (ys v).k = 0 ∧ 1 ≤ (ys v).e ∧ (ys v).e ≤ p)
    (hxs : ∀ v, v < 7 + 3 * T + M → xs v = chartF E 0 (dbl (ys v))) :
    ∀ v, v < 7 + 3 * T + M + M + 3 + 2 * T → ∃ A : Arith p E,
      lowr (o + 1) (wF enc (paperOutputsS R ord (netL T M) xs v)) = (netFn T M v).eval A ys := by
  intro v hv
  have hget : paperOutputsS R ord (netL T M) xs v =
      paperNeuronGS R (ord v) (ofN (netFn T M v)) xs := by
    unfold paperOutputsS netL
    rw [List.getElem?_map, List.getElem?_range hv]
    exact paperNeuronS_ofN R _ _ xs
  have hle : ∀ u, u < 7 + 3 * T + M → (ys u).e ≤ p := by
    intro u hu
    by_cases h : u < 7 + 3 * T
    · rw [hlo u h]; omega
    · exact (hhi u (by omega) hu).2.2
  have hch : ∀ u, u < 7 + 3 * T + M → Ch p E 0 (dbl (ys u)) := fun u hu =>
    ⟨hsgn u hu, Nat.zero_le _, show (ys u).e + 1 < 2 ^ (E - 1) + 0 by have := hle u hu; omega,
      (hwf u hu).2⟩
  have hxw : ∀ j, j < 7 + 3 * T + M → (xs j).wf p E := fun j hj => by
    rw [hxs j hj]; exact (hch j hj).wf hE
  have hlw : ∀ z : Flt, z.e ≤ p → lowr (o + 1) (wF enc (chartF E 0 (dbl z))) = z := by
    intro z hze
    rw [wF_chart0 enc _ (hcode _ (show 1 ≤ z.e + 1 by omega) (show z.e + 1 ≤ p + 1 by omega))]
    cases z with
    | mk s e k => simp only [lowr, dbl, Flt.mk.injEq, true_and, and_true]; omega
  rw [hget]
  rcases netFn_args' T M v hM hv with ⟨u, hu, hud⟩ | ⟨a, b, hab, ha1, ha, hb⟩
  · rw [hu]
    refine ⟨mkCopyA (ys u) (ys u) (fun _ _ => rfl), ?_⟩
    rw [show ofN (.copy u) = .copy u from rfl, gS_copy R hE (hord v) (by omega) xs hxw u hud,
      hxs u hud, chart_relu (show (dbl (ys u)).s = false from hsgn u hud), hlw _ (hle u hud)]
    simp [Neuron.eval, mkCopyA]
  · rw [hab]
    obtain ⟨hak, hae1, haep⟩ := hhi a ha1 ha
    refine ⟨mkAddA (ys a) (ys b)
      (lowr (o + 1) (wF enc (paperNeuronGS R (ord v) (ofN (.add a b)) xs)))
      (fun z _ _ hz hzw hval => ?_), ?_⟩
    · have hze := e_le_of_sum hak hae1 (hlo b hb) (hwf b (by omega)).2 hval
      rw [show ofN (.add a b) = .add a b from rfl,
        gS_add R hE (hord v) xs hxw a b (by omega) (by omega) (by omega) _ _ (dbl z)
          (hxs a ha) (hxs b (by omega)) (hch a ha) (hch b (by omega))
          ⟨hz, Nat.zero_le _, show z.e + 1 < 2 ^ (E - 1) + 0 by omega, hzw.2⟩
          (by rw [val_dbl, val_dbl, val_dbl, hval, Nat.mul_add])]
      exact hlw z (by omega)
    · simp [Neuron.eval, mkAddA]

/-- Generic LSB theorem: signed inputs, any encoding whose codes on `[1, p+1]` are `t + o`. -/
theorem lsb_gen {p W N T M o : Nat} (E : Nat) {H V : Nat → Nat → Bool} {init : List Nat}
    {ex : Nat → Nat} (enc : ExpEnc E) (hE : 2 ≤ E) (R : SignedArith p E) (ord : Nat → List Nat)
    (hord : ∀ v, (ord v).Perm (List.range (7 + 3 * T + M)))
    (hW : 1 ≤ W) (hN : N = W * W) (hp : p = N + W) (hpH : p + 1 < 2 ^ (E - 1))
    (hM : M = init.length + 4) (hm : init.length ≤ W) (hT : ∀ t ∈ init, t < T)
    (hex0 : ex 0 = 1) (hex1 : ex 1 = W) (hex2 : ex 2 = N) (hex3 : ex 3 = p)
    (hexc : ∀ c, ex (4 + c) = c + 1)
    (hc : ∀ t, 1 ≤ t → t ≤ p + 1 → enc.code (t : Int) = t + o ∧ t + o < 2 ^ E) :
    (∃ xs : Nat → FZS, (∀ v, v < 7 + 3 * T + M → (xs v).wf p E) ∧
      (phi1FB T M E ex o).holds (1 + E + p) (fun v i => (xs v).word p E enc i) ∧
      (phi2F T E (7 + 3 * T + M) (7 + 3 * T + M + M) H V init).holds (1 + E + p)
        (fun v i => (paperOutputsS R ord (netL T M) xs v).word p E enc i)) ↔
      SolvW W T H V init := by
  have hHE := two_pow_E hE
  have hpE : p < 2 ^ E := by omega
  have hexr := hexr_of (M := M) hW hN hp hex0 hex1 hex2 hex3 hexc (by omega)
  have hc' : ∀ t, 1 ≤ t → t ≤ p + 1 → t < 2 ^ (E - 1) ∧ enc.code (t : Int) = t + o ∧
      t + o < 2 ^ E := fun t h1 h2 => ⟨by omega, hc t h1 h2⟩
  have hexp : ∀ i, i < M → ex i ≤ p := fun i hi => (hexr i hi).2
  have hcode : ∀ t, 1 ≤ t → t ≤ p + 1 → enc.code (t : Int) = t + o := fun t h1 h2 => (hc t h1 h2).1
  have core : ∀ (ys : Nat → Flt) (xs : Nat → FZS), (∀ v, v < 7 + 3 * T + M → (ys v).wf p E) →
      ys 0 = ⟨false, 0, 0⟩ → (∀ u, u < 6 + 3 * T → (ys (u + 1)).s = false ∧ (ys (u + 1)).e = 0) →
      (∀ i, i < M → ys (7 + 3 * T + i) = ⟨false, ex i, 0⟩) →
      (∀ v, v < 7 + 3 * T + M → xs v = chartF E 0 (dbl (ys v))) →
      ((phi2F T E (7 + 3 * T + M) (7 + 3 * T + M + M) H V init).holds (1 + E + p)
        (fun v i => (paperOutputsS R ord (netL T M) xs v).word p E enc i) ↔
        GoodP p W N T H V init (fun v j => mb p (ys v) j)) := by
    intro ys xs hwf hJ hfree hX hxs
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
    simp only [word_wF]
    refine (phi2F_minv _ _ _ _ _ _ _ _ _ _
      (fun v i hi => (bit_lowr p E (o + 1) _ i hi).symm)).trans ?_
    exact phi2_iff_out _ ys hW hN hp hpE hM hm hT hex0 hex1 hex2 hex3 hexc hwf hJ hfree hX
      (lsb_hout enc hE R ord (by omega) hord hpH hcode ys xs hwf (sgn_of ys hJ hfree hX) hlo hhi hxs)
  constructor
  · rintro ⟨xs, hwf, h1, h2⟩
    obtain ⟨hJ, hfree, hX⟩ := (phi1S_iff enc hE xs hwf hc' hexp).mp h1
    have key : ∀ v, v < 7 + 3 * T + M → ∃ w : Flt, xs v = chartF E 0 w ∧ 1 ≤ w.e ∧ w.e ≤ p + 1 := by
      intro v hv
      by_cases h0 : v = 0
      · subst h0; exact ⟨_, hJ, Nat.le_refl 1, show 1 ≤ p + 1 by omega⟩
      by_cases h1 : v < 7 + 3 * T
      · obtain ⟨k, hk⟩ := hfree (v - 1) (by omega)
        rw [show v - 1 + 1 = v by omega] at hk
        exact ⟨_, hk, Nat.le_refl 1, show 1 ≤ p + 1 by omega⟩
      · have := hX (v - (7 + 3 * T)) (by omega)
        rw [show 7 + 3 * T + (v - (7 + 3 * T)) = v by omega] at this
        exact ⟨_, this, by simp, by simp; exact hexp _ (by omega)⟩
    let ys : Nat → Flt := fun v => hlv (toF (xs v))
    have hxs : ∀ v, v < 7 + 3 * T + M → xs v = chartF E 0 (dbl (ys v)) := by
      intro v hv
      obtain ⟨w, hw, he, -⟩ := key v hv
      show xs v = chartF E 0 (dbl (hlv (toF (xs v))))
      rw [hw, toF_chart0, dbl_hlv he]
    have hwfy : ∀ v, v < 7 + 3 * T + M → (ys v).wf p E := by
      intro v hv
      obtain ⟨w, hw, he, he2⟩ := key v hv
      have h := hwf v hv
      rw [hw] at h
      show (hlv (toF (xs v))).wf p E
      rw [hw, toF_chart0]
      exact ⟨show w.e - 1 < 2 ^ E by omega, h.2.2⟩
    have hJy : ys 0 = ⟨false, 0, 0⟩ := by
      show hlv (toF (xs 0)) = _; rw [hJ, toF_chart0]; rfl
    have hfreey : ∀ u, u < 6 + 3 * T → (ys (u + 1)).s = false ∧ (ys (u + 1)).e = 0 := by
      intro u hu
      obtain ⟨k, hk⟩ := hfree u hu
      show (hlv (toF (xs (u + 1)))).s = false ∧ (hlv (toF (xs (u + 1)))).e = 0
      rw [hk, toF_chart0]; exact ⟨rfl, rfl⟩
    have hXy : ∀ i, i < M → ys (7 + 3 * T + i) = ⟨false, ex i, 0⟩ := by
      intro i hi
      show hlv (toF (xs _)) = _
      rw [hX i hi, toF_chart0]; simp [hlv]
    exact good_solvable hW hN hp hm hT ((core ys xs hwfy hJy hfreey hXy hxs).mp h2)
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
    let xs : Nat → FZS := fun v => chartF E 0 (dbl (ys v))
    have hwfx : ∀ v, v < 7 + 3 * T + M → (xs v).wf p E := fun v hv =>
      Ch.wf hE ⟨rfl, Nat.zero_le _, show (ys v).e + 1 < 2 ^ (E - 1) + 0 by have := hle v hv; omega,
        kOf_lt p _⟩
    refine ⟨xs, hwfx, (phi1S_iff enc hE xs hwfx hc' hexp).mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · show chartF E 0 (dbl (ys 0)) = _; rw [hJ]; rfl
    · intro u hu
      refine ⟨(ys (u + 1)).k, ?_⟩
      show chartF E 0 ⟨(ys (u + 1)).s, (ys (u + 1)).e + 1, (ys (u + 1)).k⟩ = _
      rw [(hfree u hu).1, (hfree u hu).2]
    · intro i hi
      show chartF E 0 (dbl (ys _)) = _; rw [hX i hi]; rfl
    · apply (core ys xs hwf hJ hfree hX (fun _ _ => rfl)).mpr
      rw [hF]
      exact complete_good hW hN hp hm hτ hinit hH hV

theorem two_pow_2n3 (n : Nat) : 2 ^ (2 * n + 3) = 2 * 2 ^ (2 * n + 2) := by
  rw [Nat.pow_succ]; omega

/-- **Theorem 1.** LSB-first literals, signed §2 domain, every unsigned-extended encoding,
every operand-level arithmetic, every summation order. -/
theorem reduction_correct_lsb_signed_uext (I : TilingInst) (hI : I.wf)
    (enc : UnsignedExtEnc (reduceZ I).E) (R : SignedArith (reduceZ I).p (reduceZ I).E)
    (ord : Nat → List Nat) (hord : ∀ v, (ord v).Perm (List.range (reduceZ I).d)) :
    (reduceZ I).SatSignedLSB enc.toExpEnc R ord ↔ I.Solvable := by
  have hpH := p_succ_lt_two_pow_E I.n
  have hEE := two_pow_2n3 I.n
  have hE1 : 2 * I.n + 3 - 1 = 2 * I.n + 2 := by omega
  exact lsb_gen (p := 4 ^ I.n + 2 ^ I.n) (W := 2 ^ I.n) (N := 4 ^ I.n) (M := I.init.length + 4)
    (ex := mkExp I.n) (o := 0) (T := I.T) (H := I.H) (V := I.V) (init := I.init) (2 * I.n + 3)
    enc.toExpEnc (by omega) R ord hord Nat.one_le_two_pow (four_pow I.n) rfl (by rw [hE1]; exact hpH)
    rfl hI.1 hI.2 (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp])
    (mkExp_add4 I.n)
    (fun t _ h2 => ⟨enc.nonneg_eq t (by show t < 2 ^ (2 * I.n + 3 - 1); rw [hE1]; omega),
      by omega⟩)

theorem reduceZBiased_E (c : Nat) (I : TilingInst) : 2 ≤ (reduceZBiased c I).E := by
  show 2 ≤ 2 * I.n + 3; omega

/-- **Theorem 2.** LSB-first literals with the input pins written in the biased encoding
`code e = e + (2^(E-1) - c)` (`c = 2`: §2 minimum at code 0; `c = 1`: IEEE-754). -/
theorem reduction_correct_lsb_signed_biased (I : TilingInst) (hI : I.wf) (c : Nat)
    (hc : c = 1 ∨ c = 2) (R : SignedArith (reduceZBiased c I).p (reduceZBiased c I).E)
    (ord : Nat → List Nat) (hord : ∀ v, (ord v).Perm (List.range (reduceZBiased c I).d)) :
    (reduceZBiased c I).SatSignedLSB (biasedEnc _ c (reduceZBiased_E c I) hc) R ord ↔
      I.Solvable := by
  have hpH := p_succ_lt_two_pow_E I.n
  have hEE := two_pow_2n3 I.n
  have hEB : 2 ^ (reduceZBiased c I).E = 2 ^ (2 * I.n + 3) := rfl
  have hN1 : 1 ≤ 4 ^ I.n := Nat.one_le_pow _ _ (by decide)
  have hW1 : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  have hE1 : 2 * I.n + 3 - 1 = 2 * I.n + 2 := by omega
  exact lsb_gen (p := 4 ^ I.n + 2 ^ I.n) (W := 2 ^ I.n) (N := 4 ^ I.n) (M := I.init.length + 4)
    (ex := mkExp I.n) (o := 2 ^ (2 * I.n + 2) - c) (T := I.T) (H := I.H) (V := I.V)
    (init := I.init) (2 * I.n + 3) (biasedEnc _ c (reduceZBiased_E c I) hc) (by omega) R ord hord
    Nat.one_le_two_pow (four_pow I.n) rfl (by rw [hE1]; exact hpH) rfl hI.1 hI.2
    (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (mkExp_add4 I.n)
    (fun t _ h2 => ⟨by
      show ((t : Int) + (2 ^ (2 * I.n + 3 - 1) - (c : Int))).toNat = _
      rw [hE1, ipow2]; omega, by omega⟩)

/-! ### Constants and size of `reduceZBiased` -/

theorem phi1FB_ok (T M E : Nat) (ex : Nat → Nat) (o Bv : Nat) (hB : 7 + 3 * T + M ≤ Bv)
    (h1 : 1 + o < 2 ^ E) (hex : ∀ i, i < M → ex i + 1 + o < 2 ^ E) :
    (phi1FB T M E ex o).ok Bv (E + 1) := by
  have h2 : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [Nat.pow_succ]; omega
  simp only [phi1FB, Fml.ok, Term.ok, allRange_ok, LOW_lt]
  refine ⟨⟨by omega, by omega⟩, fun u hu => ⟨⟨by omega, trivial⟩, by omega⟩,
    fun i hi => ⟨by omega, ?_⟩⟩
  have := hex i hi; omega

theorem phi1FB_nodes (T M E : Nat) (ex : Nat → Nat) (o : Nat) :
    (phi1FB T M E ex o).nodes ≤ 18 * T + 4 * M + 50 := by
  have h1 := allRange_nodes (6 + 3 * T) 5
    (fun u => .eq (.and (.var (u + 1)) (.const (LOW E))) (.const (2 * (1 + o))))
    (fun _ _ => by simp [Fml.nodes, Term.nodes])
  have h2 := allRange_nodes M 3 (fun i => .eq (.var (7 + 3 * T + i)) (.const (2 * (ex i + 1 + o))))
    (fun _ _ => by simp [Fml.nodes, Term.nodes])
  simp only [phi1FB, Fml.nodes, Term.nodes]
  omega

theorem reduceZBiased_phi1_ok (c : Nat) (I : TilingInst) (hI : I.wf) :
    (reduceZBiased c I).phi1.ok
      (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4) + 3 + 2 * I.T)
      ((reduceZBiased c I).E + 1) := by
  have hpH := p_succ_lt_two_pow_E I.n
  have hEE := two_pow_2n3 I.n
  have hEB : 2 ^ (reduceZBiased c I).E = 2 ^ (2 * I.n + 3) := rfl
  have hN1 : 1 ≤ 4 ^ I.n := Nat.one_le_pow _ _ (by decide)
  have hW1 : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  exact phi1FB_ok _ _ _ _ _ _ (by omega) (by omega) (fun i hi => by
    have := mkExp_le_p I.n I.init.length i hI.1 hi
    omega)

/-- Every literal of `reduceZBiased c I` is `< 2^(E+1)` (sign and exponent fields only). -/
theorem reduceZBiased_consts (c : Nat) (I : TilingInst) (hI : I.wf) :
    ∀ x ∈ (reduceZBiased c I).phi1.consts ++ (reduceZBiased c I).phi2.consts,
      x < 2 ^ ((reduceZBiased c I).E + 1) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact Fml.ok_consts _ (reduceZBiased_phi1_ok c I hI) x hx
  · exact Fml.ok_consts _ (reduceZ_phi2_ok I hI) x hx

/-- Polynomial (cubic) size of `reduceZBiased c I`. -/
theorem reduceZBiased_size (c : Nat) (I : TilingInst) (hI : I.wf) :
    (reduceZBiased c I).phi1.size + (reduceZBiased c I).phi2.size + (reduceZBiased c I).net.length ≤
      12000 * (I.T + I.init.length + I.n + 1) ^ 3 := by
  have s1 := Fml.size_le _ (reduceZBiased_phi1_ok c I hI)
  have s2 := Fml.size_le _ (reduceZ_phi2_ok I hI)
  have n1 := phi1FB_nodes I.T (I.init.length + 4) (2 * I.n + 3) (mkExp I.n) (2 ^ (2 * I.n + 2) - c)
  have n2 := phi2_nodes I.T (2 * I.n + 3) (7 + 3 * I.T + (I.init.length + 4))
    (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4)) I.H I.V I.init
  have hnet : (reduceZBiased c I).net.length =
      7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4) + 3 + 2 * I.T :=
    reduce_net_length I
  rw [hnet]
  simp only [reduceZBiased, reduceZ] at s1 s2 ⊢
  generalize hK : I.T + I.init.length + I.n + 1 = K
  have hTK : I.T ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have hTT : I.T * I.T ≤ K * K := Nat.mul_le_mul hTK hTK
  have hKK : K ≤ K * K := Nat.le_mul_of_pos_left K hK1
  generalize hS : 7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4) + 3 + 2 * I.T +
    (2 * I.n + 3 + 1) + 2 = S at s1 s2
  have hS24 : S ≤ 24 * K := by omega
  have hN : (phi1FB I.T (I.init.length + 4) (2 * I.n + 3) (mkExp I.n) (2 ^ (2 * I.n + 2) - c)).nodes +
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


/-! ## 6. MSB-first literals: shared machinery -/

/-- `Reach(F, BV)` over the signed §2 domain with MSB-first literals (`Fml.holdsMSB`). -/
def InstMSB.SatSignedMSB (I : InstMSB) (enc : ExpEnc I.E) (R : SignedArith I.p I.E)
    (ord : Nat → List Nat) : Prop :=
  ∃ xs : Nat → FZS, (∀ v, v < I.d → (xs v).wf I.p I.E) ∧
    I.phi1.holdsMSB (1 + I.E + I.p) (fun v i => (xs v).word I.p I.E enc i) ∧
    I.phi2.holdsMSB (1 + I.E + I.p)
      (fun v i => (paperNeuronGS R (ord v) (I.net.getD v (.constB 0)) xs).word I.p I.E enc i)

theorem rep_var {P E : Nat} (enc : ExpEnc E) (out : Nat → FZS) (v : Nat) :
    Rep P E (fun v i => (out v).word P E enc i) (.var v) (wF enc (out v)) :=
  fun i _ => by simp only [Term.evMSB]; exact word_wF P E enc (out v) i

theorem rep_varF {P E : Nat} (enc : ExpEnc E) (out : Nat → FZS) (v : Nat) {w : Flt}
    (h : wF enc (out v) = w) : Rep P E (fun v i => (out v).word P E enc i) (.var v) w := by
  have := rep_var (P := P) enc out v; rwa [h] at this

theorem wF_chart {E o : Nat} (enc : ExpEnc E) (w : Flt)
    (h : enc.code ((w.e : Int) - (o : Int)) = w.e) : wF enc (chartF E o w) = w := by
  cases w; simp only [wF, chartF] at h ⊢; rw [h]

theorem reluS_wf {p E : Nat} {x : FZS} (hx : x.wf p E) : (reluS x).wf p E := by
  cases x with
  | zero => trivial
  | flt s e k => cases s <;> first | trivial | exact hx

theorem le_of_and_pow {x j : Nat} (h : x &&& 2 ^ j = 2 ^ j) : 2 ^ j ≤ x := by
  have := congrArg (fun y => y.testBit j) h
  simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact Nat.ge_two_pow_of_testBit this

theorem and_top {m a : Nat} (ha : a < 2 ^ m) : (2 ^ m + a) &&& 2 ^ m = 2 ^ m := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, tb_top ha, Nat.testBit_two_pow]
  by_cases h : m = i
  · subst h; simp
  · simp [h, Ne.symm h]

theorem or_top {m a : Nat} (ha : a < 2 ^ m) : 2 ^ m ||| a = 2 ^ m + a := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, tb_top ha, Nat.testBit_two_pow]
  by_cases h : m = i
  · subst h; simp
  · simp [h, Ne.symm h]

theorem xor_top2 {m a b : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    (2 ^ m + a) ^^^ (2 ^ m + b) = a ^^^ b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, tb_top ha, tb_top hb, Nat.testBit_xor]
  by_cases h : i = m
  · subst h; simp [testBit_ge ha (Nat.le_refl _), testBit_ge hb (Nat.le_refl _)]
  · simp [h]

/-- `¬ t` where `t` is the word of `⟨false, 0, 2^P - 2^q⟩`: `1` on sign, exponent and the last
`q` mantissa positions. -/
theorem rep_not_mant {P E q : Nat} {σ : Nat → Nat → Bool} {t : Term} (hq : q ≤ P)
    (h : Rep P E σ t ⟨false, 0, 2 ^ P - 2 ^ q⟩) :
    Rep P E σ (.not t) ⟨true, 2 ^ E - 1, 2 ^ q - 1⟩ := by
  intro i hi
  show (!t.evMSB _ _ i) = _
  rw [h i hi]
  unfold bit
  by_cases h0 : i = 0
  · simp [h0]
  by_cases hE : i ≤ E
  · rw [ifN h0, ifP hE, ifN h0, ifP hE, Nat.testBit_two_pow_sub_one]; simp; omega
  rw [ifN h0, ifN hE, ifP (by omega), ifN h0, ifN hE, ifP (by omega), tb_sub_pow hq,
    Nat.testBit_two_pow_sub_one]
  by_cases h' : E + P - i < q <;> simp [h'] <;> omega

theorem window_of_rep {P E p0 q : Nat} {σ : Nat → Nat → Bool} {L : Term} (hPq : P = p0 + q)
    (h : Rep P E σ L ⟨true, 2 ^ E - 1, 2 ^ q - 1⟩) :
    ∀ i, i < 1 + E + P → L.evMSB (1 + E + P) σ i = !decide (E < i ∧ i ≤ E + p0) := by
  intro i hi
  rw [h i hi]
  unfold bit
  by_cases h0 : i = 0
  · simp [h0]
  by_cases hE : i ≤ E
  · rw [ifN h0, ifP hE, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega : i - 1 < E),
      decide_eq_false (by omega : ¬ (E < i ∧ i ≤ E + p0))]; rfl
  rw [ifN h0, ifN hE, ifP (by omega), Nat.testBit_two_pow_sub_one]
  by_cases h' : E + P - i < q
  · rw [decide_eq_true h', decide_eq_false (by omega : ¬ (E < i ∧ i ≤ E + p0))]; rfl
  · rw [decide_eq_false h', decide_eq_true (by omega : E < i ∧ i ≤ E + p0)]; rfl

/-- Tiling inputs: exponent raised by `h + 1`, mantissa extended by `δ` zero bits. -/
def liftF (h δ : Nat) (y : Flt) : Flt := ⟨y.s, y.e + (h + 1), y.k * 2 ^ δ⟩

theorem val_liftF (p0 δ h : Nat) (y : Flt) :
    val (p0 + δ) (liftF h δ y) = 2 ^ (h + 1) * 2 ^ δ * val p0 y := by
  simp only [val, liftF, Nat.pow_add]; grind

theorem word_trcL {p0 δ E m : Nat} (x : Flt) (i : Nat) (h1 : E < i) (h2 : i ≤ E + p0) :
    bit (p0 + δ) E x i = bit p0 E (trc δ (lowr m x)) i := by
  unfold bit trc lowr
  rw [ifN (by omega), ifN (by omega), ifP (by omega), ifN (by omega), ifN (by omega),
    ifP (by omega), Nat.testBit_div_two_pow]
  congr 1; omega

/-- The tiling part of an MSB instance over signed inputs in chart `o` (word codes offset by
`h`): the `L`-masked `phi2F` holds iff the truncated, lowered inputs are a good tiling. -/
theorem tilingS {p0 δ E T M d o h W N : Nat} {H V : Nat → Nat → Bool} {init : List Nat}
    {ex : Nat → Nat} (enc : ExpEnc E) (hE : 2 ≤ E) (R : SignedArith (p0 + δ) E)
    (ord : Nat → List Nat) (hord : ∀ v, (ord v).Perm (List.range d)) (hd : 7 + 3 * T + M ≤ d)
    (hW : 1 ≤ W) (hN : N = W * W) (hp0 : p0 = N + W) (hpE : p0 < 2 ^ E)
    (hM : M = init.length + 4) (hm : init.length ≤ W) (hT : ∀ t ∈ init, t < T)
    (hex0 : ex 0 = 1) (hex1 : ex 1 = W) (hex2 : ex 2 = N) (hex3 : ex 3 = p0)
    (hexc : ∀ c, ex (4 + c) = c + 1)
    (hrange : h + p0 + 2 ≤ 2 ^ (E - 1) + o) (ho : o ≤ h + 1 + shiftE E)
    (hcode : ∀ a, h + 1 ≤ a → a ≤ h + p0 + 1 → enc.code ((a : Int) - (o : Int)) = a)
    (xs : Nat → FZS) (hwfx : ∀ j, j < d → (xs j).wf (p0 + δ) E) (out : Nat → FZS)
    (hdef : ∀ v, v < 7 + 3 * T + M + M + 3 + 2 * T →
      out v = paperNeuronGS R (ord v) (ofN (netFn T M v)) xs)
    (L : Term) (hL : ∀ i, i < 1 + E + (p0 + δ) →
      L.evMSB (1 + E + (p0 + δ)) (fun v i => (out v).word (p0 + δ) E enc i) i =
        !decide (E < i ∧ i ≤ E + p0))
    (ys : Nat → Flt) (hxs : ∀ v, v < 7 + 3 * T + M → xs v = chartF E o (liftF h δ (ys v)))
    (hwf : ∀ v, v < 7 + 3 * T + M → (ys v).wf p0 E) (hJ : ys 0 = ⟨false, 0, 0⟩)
    (hfree : ∀ u, u < 6 + 3 * T → (ys (u + 1)).s = false ∧ (ys (u + 1)).e = 0)
    (hX : ∀ i, i < M → ys (7 + 3 * T + i) = ⟨false, ex i, 0⟩) :
    (Fml.trL L (phi2F T E (7 + 3 * T + M) (7 + 3 * T + M + M) H V init)).holdsMSB
        (1 + E + (p0 + δ)) (fun v i => (out v).word (p0 + δ) E enc i) ↔
      GoodP p0 W N T H V init (fun v j => mb p0 (ys v) j) := by
  have hexr := hexr_of (M := M) hW hN hp0 hex0 hex1 hex2 hex3 hexc (by omega)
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
  have hsgn := sgn_of ys hJ hfree hX
  have hle : ∀ u, u < 7 + 3 * T + M → (ys u).e ≤ p0 := by
    intro u hu
    by_cases h' : u < 7 + 3 * T
    · rw [hlo u h']; omega
    · exact (hhi u (by omega) hu).2.2
  have hkw : ∀ k, k < 2 ^ p0 → k * 2 ^ δ < 2 ^ (p0 + δ) := fun k hk => by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos δ)
  have hch : ∀ z : Flt, z.s = false → z.e ≤ p0 → z.k < 2 ^ p0 → Ch (p0 + δ) E o (liftF h δ z) :=
    fun z hs he hk => ⟨hs, by simp only [liftF]; omega, by simp only [liftF]; omega, hkw _ hk⟩
  have unl : ∀ z : Flt, z.e ≤ p0 → trc δ (lowr (h + 1) (wF enc (chartF E o (liftF h δ z)))) = z := by
    intro z hz
    rw [wF_chart enc _ (hcode _ (by simp only [liftF]; omega) (by simp only [liftF]; omega))]
    cases z with
    | mk s e k =>
      simp only [liftF, lowr, trc, Flt.mk.injEq, true_and]
      exact ⟨by omega, Nat.mul_div_cancel _ (Nat.two_pow_pos δ)⟩
  have hout : ∀ v, v < 7 + 3 * T + M + M + 3 + 2 * T → ∃ A : Arith p0 E,
      trc δ (lowr (h + 1) (wF enc (out v))) = (netFn T M v).eval A ys := by
    intro v hv
    rw [hdef v hv]
    rcases netFn_args' T M v (by omega) hv with ⟨u, hu, hud⟩ | ⟨a, b, hab, ha1, ha, hb⟩
    · rw [hu]
      refine ⟨mkCopyA (ys u) (ys u) (fun _ _ => rfl), ?_⟩
      rw [show ofN (.copy u) = .copy u from rfl, gS_copy R hE (hord v) (by omega) xs hwfx u (by omega),
        hxs u hud, chart_relu (show (liftF h δ (ys u)).s = false from hsgn u hud),
        unl _ (hle u hud)]
      simp [Neuron.eval, mkCopyA]
    · rw [hab]
      obtain ⟨hak, hae1, haep⟩ := hhi a ha1 ha
      refine ⟨mkAddA (ys a) (ys b)
        (trc δ (lowr (h + 1) (wF enc (paperNeuronGS R (ord v) (ofN (.add a b)) xs))))
        (fun z _ _ hz hzw hval => ?_), ?_⟩
      · have hze := e_le_of_sum hak hae1 (hlo b hb) (hwf b (by omega)).2 hval
        rw [show ofN (.add a b) = .add a b from rfl,
          gS_add R hE (hord v) xs hwfx a b (by omega) (by omega) (by omega) _ _ (liftF h δ z)
            (hxs a ha) (hxs b (by omega)) (hch _ (hsgn a ha) (hle a ha) (hwf a ha).2)
            (hch _ (hsgn b (by omega)) (hle b (by omega)) (hwf b (by omega)).2)
            (hch z hz (by omega) hzw.2)
            (by rw [val_liftF, val_liftF, val_liftF, hval, Nat.mul_add])]
        exact unl z (by omega)
      · simp [Neuron.eval, mkAddA]
  refine ((phi2F_trok T E (7 + 3 * T + M) (7 + 3 * T + M + M) p0
      (7 + 3 * T + M + M + 3 + 2 * T) H V init) _ _
      (fun v i => bit p0 E (trc δ (lowr (h + 1) (wF enc (out v)))) i) L (by omega)
      hL (fun v i h1 h2 => by simp only [word_wF]; exact word_trcL _ i h1 h2)
      (phi2_ok T E M H V init (by omega) hT)).trans ?_
  exact phi2_iff_out _ ys hW hN hp0 hpE hM hm hT hex0 hex1 hex2 hex3 hexc hwf hJ hfree hX hout


/-! ## 7. MSB-first literals, biased encodings: `reduceMSBBiased`

All values are scaled by `2^c` (`c` = the bias deficit, `B = 2^(E-1) - c`), so every value
`2^c · 2^v (1 + k/2^P)` has exponent code `2^(E-1) + v`. Constants (biases `≤ 17·2^c ≤ 68`):
`C₀ = 2^c`, `Y₀ = 2·2^c`, `Y₁ = 4·2^c`, `Y₂ = 16·2^c`, `M₀ = 3·2^c`, `M₂ = 17·2^c`;
basis steps synthesise `Y_{s+3} = 2^(c + 2^(s+3))`; `U` and the tiling inputs are pinned on all
`E` exponent bits by masks built from `C₀` and `Y_j ⊕ C₀`. Literals are only `0`, `1`, `3`. -/

def oBB (T M s : Nat) : Nat := nL T M + 8 + 6 * s
def oYB (T M j : Nat) : Nat :=
  if j = 0 then nL T M + 1 else if j = 1 then nL T M + 2 else if j = 2 then nL T M + 3
  else oBB T M (j - 3)
def oMB (T M j : Nat) : Nat := if j = 2 then nL T M + 5 else oBB T M (j - 3) + 4

def stepNB (T M m s : Nat) : Nat → NeuronG
  | 0 => .copy (iY T M s)
  | 1 => .copy (iZ T M s)
  | 2 => .scale 2 (iY T M s)
  | 3 => .scale 3 (iY T M s)
  | 4 => .addB (iY T M s) (m : Int)
  | _ => if s = 0 then .addB (iZ T M 0) ((16 * m : Nat) : Int)
         else .add (iY T M (s - 1)) (iZ T M s)

def baseB (T M m : Nat) : List NeuronG :=
  [.constB (m : Int), .constB ((2 * m : Nat) : Int), .constB ((4 * m : Nat) : Int),
   .constB ((16 * m : Nat) : Int), .constB ((3 * m : Nat) : Int), .constB ((17 * m : Nat) : Int),
   .copy (7 + 3 * T + M), .addB (7 + 3 * T + M) ((4 * m : Nat) : Int)]

def netGB (T M m v : Nat) : NeuronG :=
  if v < nL T M then ofN (netFn T M v)
  else if v < nL T M + 8 then (baseB T M m).getD (v - nL T M) (.constB 0)
  else stepNB T M m ((v - (nL T M + 8)) / 6) ((v - (nL T M + 8)) % 6)

/-- Basis step `s`: from `Y_{s+2}`, `M_{s+2}` force `Y_{s+3} = 2^(c + 2^(s+3))`. -/
def stepFB (T M s : Nat) : Fml :=
  .conj (.eq (.and (.var (oBB T M s)) (.var (nL T M))) (.var (nL T M)))
  (.conj (.eq (.and (.var (oBB T M s)) (.or (Term.xor (.var (nL T M + 1)) (.var (nL T M)))
      (.or (Term.xor (.var (nL T M + 2)) (.var (nL T M)))
        (Term.xor (.var (nL T M + 3)) (.var (nL T M)))))) (.const 0))
  (.conj (.eq (.and (.var (oBB T M s)) (.const 3)) (.const 0))
  (.conj (.eq (Term.xor (.var (oBB T M s + 3)) (.var (oBB T M s + 2)))
              (Term.xor (.var (nL T M + 4)) (.var (nL T M + 1))))
  (.conj (.eq (.var (oBB T M s + 1))
              (Term.xor (Term.xor (.var (oMB T M (s + 2))) (.var (oYB T M (s + 2))))
                (.var (nL T M))))
  (.eq (Term.xor (.var (oBB T M s + 4)) (.var (oBB T M s)))
       (Term.xor (.var (oBB T M s + 5)) (.var (oMB T M (s + 2)))))))))

/-- `C₀ | ⋁_{v_j = 1} (Y_j ⊕ C₀)`: the word of `2^(c + v)` (code `2^(E-1) + v`). -/
def expOrB (T M v : Nat) : Nat → Term
  | 0 => .const 0
  | j + 1 => .or (expOrB T M v j)
      (if v.testBit j then Term.xor (.var (oYB T M j)) (.var (nL T M)) else .const 0)

def expTB (T M E v : Nat) : Term := .or (.var (nL T M)) (expOrB T M v (E - 1))

def LtB (T M : Nat) : Term := .not (Term.xor (.var (nL T M + 7)) (.var (nL T M + 2)))

def pinFB (T M E : Nat) (ex : Nat → Nat) : Fml :=
  .conj (.eq (.var 0) (.var (nL T M + 1)))
  (.conj (allRange M (fun i => .eq (.var (7 + 3 * T + i)) (expTB T M E (ex i + 1))))
  (.conj (.eq (.and (.var (nL T M + 6)) (expTB T M E (2 ^ (E - 1) - 1))) (.var (nL T M + 1)))
  (.conj (.eq (.and (.var (nL T M + 6)) (.const 1)) (.const 0))
  (.conj (.eq (Term.xor (.var (nL T M + 6)) (.var (nL T M + 7)))
              (.or (Term.xor (.var (7 + 3 * T + M + 3)) (.var (7 + 3 * T + 3)))
                   (Term.xor (.var (nL T M + 1)) (.var (nL T M + 2)))))
  (allRange (6 + 3 * T) (fun u => .eq (.and (.var (u + 1)) (LtB T M)) (.var (nL T M + 1))))))))

/-- MSB-first reduction for the biased encodings: `W = 2^n`, `N = 4^n`, `p₀ = N + W`,
`E = 2n + 4`, `P = 2^(E-1) - 2 = 8·4^n - 2`, `2n` basis steps. -/
def reduceMSBBiased (c : Nat) (I : TilingInst) : InstMSB where
  p := 8 * 4 ^ I.n - 2
  E := 2 * I.n + 4
  d := 7 + 3 * I.T + (I.init.length + 4) + 1 + 2 * (2 * I.n)
  net := (List.range (nL I.T (I.init.length + 4) + 8 + 6 * (2 * I.n))).map
    (netGB I.T (I.init.length + 4) (2 ^ c))
  phi1 := trueF
  phi2 := .conj (allRange (2 * I.n) (stepFB I.T (I.init.length + 4)))
    (.conj (pinFB I.T (I.init.length + 4) (2 * I.n + 4) (mkExp I.n))
      (Fml.trL (LtB I.T (I.init.length + 4))
        (phi2F I.T (2 * I.n + 4) (7 + 3 * I.T + (I.init.length + 4))
          (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4)) I.H I.V I.init)))

theorem netGB_lt (T M m v : Nat) (hv : v < nL T M) : netGB T M m v = ofN (netFn T M v) := by
  unfold netGB; rw [ifP hv]

theorem netGB_base (T M m r : Nat) (hr : r < 8) :
    netGB T M m (nL T M + r) = (baseB T M m).getD r (.constB 0) := by
  unfold netGB; rw [ifN (by omega), ifP (by omega), show nL T M + r - nL T M = r by omega]

theorem netGB_step (T M m s r : Nat) (hr : r < 6) :
    netGB T M m (oBB T M s + r) = stepNB T M m s r := by
  unfold netGB oBB
  rw [ifN (by omega), ifN (by omega), show (nL T M + 8 + 6 * s + r - (nL T M + 8)) / 6 = s by omega,
    show (nL T M + 8 + 6 * s + r - (nL T M + 8)) % 6 = r by omega]

/-! ### Parameters of the biased encoding -/

structure BP (P E c H B : Nat) : Prop where
  hE : 4 ≤ E
  hH : H = 2 ^ (E - 1)
  hP : P + 2 = H
  hB : B + c = H
  hc : c = 1 ∨ c = 2

namespace BP
variable {P E c H B : Nat} (hp : BP P E c H B)
include hp

theorem E2 : 2 ≤ E := by have := hp.hE; omega

theorem shift : shiftE E = P := by unfold shiftE; have := hp.hH; have := hp.hP; omega

theorem H_ge : 8 ≤ H := by
  have := hp.hE
  rw [hp.hH]
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 3 ≤ E - 1 by omega); simpa using this

theorem H8 : H % 8 = 0 := by
  have := hp.hE
  rw [hp.hH, show E - 1 = (E - 4) + 3 by omega, Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl]
  omega

theorem HE : 2 ^ E = 2 * H := by rw [hp.hH]; exact two_pow_E hp.E2

theorem ch {s : Bool} {e k : Nat} (hs : s = false) (h1 : 2 ≤ e + c) (h2 : e < H + B)
    (hk : k < 2 ^ P) : Ch P E B ⟨s, e, k⟩ := by
  have hh := hp.hH; have hb := hp.hB; have hpp := hp.hP
  refine ⟨hs, ?_, ?_, hk⟩
  · show B ≤ e + shiftE E; rw [hp.shift]; omega
  · show e < 2 ^ (E - 1) + B; rw [← hh]; omega

theorem ch_of {w : Flt} (hw : (chartF E B w).wf P E) (hs : w.s = false) : Ch P E B w := by
  have hh := hp.hH; have hb := hp.hB; have hpp := hp.hP
  unfold chartF at hw
  rw [flt_wf_iff hp.E2, hp.shift, ← hh] at hw
  obtain ⟨h1, h2, h3⟩ := hw
  refine ⟨hs, ?_, ?_, h3⟩
  · rw [hp.shift]; omega
  · rw [← hh]; omega

theorem valH0 : val P ⟨false, H, 0⟩ = 2 ^ c * 2 ^ (P + B) := by
  have hb := hp.hB
  unfold val
  show 2 ^ H * (2 ^ P + 0) = _
  rw [Nat.add_zero, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega

theorem valH (j k b : Nat) (h : 2 ^ j * (2 ^ P + k) = b * 2 ^ P) :
    val P ⟨false, H + j, k⟩ = b * 2 ^ c * 2 ^ (P + B) := by
  have key : 2 ^ c * 2 ^ (P + B) = 2 ^ H * 2 ^ P := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; have := hp.hB; omega
  unfold val
  show 2 ^ (H + j) * (2 ^ P + k) = _
  rw [Nat.pow_add, Nat.mul_assoc, h, Nat.mul_assoc b, key]
  ac_rfl

end BP

def encB {P E c H B : Nat} (hp : BP P E c H B) : ExpEnc E := biasedEnc E c hp.E2 hp.hc

theorem BP.wF_cB {P E c H B : Nat} (hp : BP P E c H B) (w : Flt) :
    wF (encB hp) (chartF E B w) = w := by
  apply wF_chart
  have hh := hp.hH; have hb := hp.hB
  show ((w.e : Int) - (B : Int) + (2 ^ (E - 1) - (c : Int))).toNat = w.e
  rw [ipow2, ← hh]; omega

theorem BP.relu_inv {P E c H B : Nat} (hp : BP P E c H B) {x : FZS} (hx : x.wf P E) {w : Flt}
    (h : wF (encB hp) (reluS x) = w) (hw : w.e ≠ 0) : x = chartF E B w ∧ w.s = false := by
  cases x with
  | zero => subst h; exact absurd rfl hw
  | flt s e k =>
    cases s with
    | true => subst h; exact absurd rfl hw
    | false =>
      subst h
      refine ⟨?_, rfl⟩
      have hh := hp.hH; have hb := hp.hB; have hpp := hp.hP; have hc := hp.hc
      rw [flt_wf_iff hp.E2, hp.shift] at hx
      obtain ⟨h1, -, -⟩ := hx
      show FZS.flt false e k =
        .flt false ((((e + (2 ^ (E - 1) - (c : Int))).toNat : Nat) : Int) - (B : Int)) k
      rw [ipow2, ← hh]
      congr 1; omega

theorem rep_cB {P E c H B : Nat} (hp : BP P E c H B) {out : Nat → FZS} {v : Nat} {w : Flt}
    (h : out v = chartF E B w) :
    Rep P E (fun v i => (out v).word P E (encB hp) i) (.var v) w :=
  rep_varF _ out v (by rw [h, hp.wF_cB])

theorem gS_scale0 {p E : Nat} (R : SignedArith p E) (hE : 2 ≤ E) {d : Nat} {L : List Nat}
    (hL : L.Perm (List.range d)) (hd : 2 ≤ d) (xs : Nat → FZS) (hxw : ∀ j, j < d → (xs j).wf p E)
    {o : Nat} (w u : Nat) (hu : u < d) (q y z : Flt) (hy : xs u = chartF E o y)
    (hq : Ch p E 0 q) (hqv : val p q = w * 2 ^ p) (hyc : Ch p E o y) (hzc : Ch p E o z)
    (hv : val p z = w * val p y) : paperNeuronGS R L (.scale w u) xs = chartF E o z :=
  gS_scale R hE hL hd xs hxw w u hu q y z hy hq (by rw [Nat.add_zero]; exact hqv) hyc hzc
    (by rw [Nat.add_zero, hqv, hv]; ac_rfl)

def outB {P E : Nat} (R : SignedArith P E) (ord : Nat → List Nat) (xs : Nat → FZS)
    (T M m v : Nat) : FZS :=
  paperNeuronGS R (ord v) (netGB T M m v) xs

theorem outB_step {P E : Nat} (R : SignedArith P E) (ord : Nat → List Nat) (xs : Nat → FZS)
    (T M m s r : Nat) (hr : r < 6) :
    outB R ord xs T M m (oBB T M s + r) = paperNeuronGS R (ord (oBB T M s + r)) (stepNB T M m s r) xs := by
  unfold outB; rw [netGB_step T M m s r hr]

section BiasedMSB
variable {P E c H B : Nat} (hp : BP P E c H B) (R : SignedArith P E) (T M d : Nat)
  (ord : Nat → List Nat) (xs : Nat → FZS)
include hp

theorem constsB (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hwf : ∀ v, v < d → (xs v).wf P E) :
    outB R ord xs T M (2 ^ c) (nL T M) = chartF E B ⟨false, H, 0⟩ ∧
    outB R ord xs T M (2 ^ c) (nL T M + 1) = chartF E B ⟨false, H + 1, 0⟩ ∧
    outB R ord xs T M (2 ^ c) (nL T M + 2) = chartF E B ⟨false, H + 2, 0⟩ ∧
    outB R ord xs T M (2 ^ c) (nL T M + 3) = chartF E B ⟨false, H + 4, 0⟩ ∧
    outB R ord xs T M (2 ^ c) (nL T M + 4) = chartF E B ⟨false, H + 1, 2 ^ (P - 1)⟩ ∧
    outB R ord xs T M (2 ^ c) (nL T M + 5) = chartF E B ⟨false, H + 4, 2 ^ (P - 4)⟩ := by
  have hE2 := hp.E2; have hb := hp.hB; have hpp := hp.hP; have hH8 := hp.H_ge
  have hcc := hp.hc
  have hP1 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hP16 : 2 ^ P = 16 * 2 ^ (P - 4) := by
    rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]; congr 1; omega
  have hlt1 : 2 ^ (P - 1) < 2 ^ P := Nat.pow_lt_pow_right (by decide) (by omega)
  have hlt4 : 2 ^ (P - 4) < 2 ^ P := Nat.pow_lt_pow_right (by decide) (by omega)
  have g : ∀ r, r < 8 → outB R ord xs T M (2 ^ c) (nL T M + r) =
      paperNeuronGS R (ord (nL T M + r)) ((baseB T M (2 ^ c)).getD r (.constB 0)) xs :=
    fun r hr => by unfold outB; rw [netGB_base T M _ r hr]
  have h0 := g 0 (by omega); simp only [Nat.add_zero] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]
    exact gS_const R hE2 (hord _) hd2 xs hwf (2 ^ c) ⟨false, H, 0⟩
      (hp.ch rfl (by omega) (by omega) (Nat.two_pow_pos P)) hp.valH0
  · rw [g 1 (by omega)]
    exact gS_const R hE2 (hord _) hd2 xs hwf (2 * 2 ^ c) _
      (hp.ch rfl (by omega) (by omega) (Nat.two_pow_pos P))
      (hp.valH 1 0 2 (by simp only [Nat.reducePow]; omega))
  · rw [g 2 (by omega)]
    exact gS_const R hE2 (hord _) hd2 xs hwf (4 * 2 ^ c) _
      (hp.ch rfl (by omega) (by omega) (Nat.two_pow_pos P))
      (hp.valH 2 0 4 (by simp only [Nat.reducePow]; omega))
  · rw [g 3 (by omega)]
    exact gS_const R hE2 (hord _) hd2 xs hwf (16 * 2 ^ c) _
      (hp.ch rfl (by omega) (by omega) (Nat.two_pow_pos P))
      (hp.valH 4 0 16 (by simp only [Nat.reducePow]; omega))
  · rw [g 4 (by omega)]
    exact gS_const R hE2 (hord _) hd2 xs hwf (3 * 2 ^ c) _
      (hp.ch rfl (by omega) (by omega) hlt1)
      (hp.valH 1 _ 3 (by simp only [Nat.reducePow]; omega))
  · rw [g 5 (by omega)]
    exact gS_const R hE2 (hord _) hd2 xs hwf (17 * 2 ^ c) _
      (hp.ch rfl (by omega) (by omega) hlt4)
      (hp.valH 4 _ 17 (by simp only [Nat.reducePow]; omega))

/-- `Y + C₀` for `Y = 2^(c + e')`, `1 ≤ e' ≤ P`. -/
theorem outB_YC (s e' : Nat) (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hwf : ∀ v, v < d → (xs v).wf P E) (hdY : iY T M s < d)
    (hy : xs (iY T M s) = chartF E B ⟨false, H + e', 0⟩) (he1 : 1 ≤ e') (heP : e' ≤ P)
    (heB : e' < B) :
    outB R ord xs T M (2 ^ c) (oBB T M s + 4) = chartF E B ⟨false, H + e', 2 ^ (P - e')⟩ := by
  have hH8 := hp.H_ge; have hcc := hp.hc
  rw [outB_step R ord xs T M _ s 4 (by omega)]
  have hEP : 2 ^ e' * 2 ^ (P - e') = 2 ^ P := by rw [← Nat.pow_add]; congr 1; omega
  have hPe : 2 ^ (P - e') < 2 ^ P := Nat.pow_lt_pow_right (by decide) (by omega)
  exact gS_addB R hp.E2 (hord _) hd2 xs hwf (2 ^ c) _ hdY ⟨false, H, 0⟩ _ _ hy
    (hp.ch rfl (by omega) (by omega) (Nat.two_pow_pos P)) hp.valH0
    (hp.ch rfl (by omega) (by omega) (Nat.two_pow_pos P)) (hp.ch rfl (by omega) (by omega) hPe)
    (by simp only [val, Nat.pow_add]; grind)

theorem stepB_iff (s : Nat) (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hwf : ∀ v, v < d → (xs v).wf P E)
    (hdY : iY T M s < d) (hdZ : iZ T M s < d) (hdY' : iY T M (s - 1) < d)
    (hDH : 2 * 2 ^ (s + 2) + 8 ≤ H)
    (hc0 : outB R ord xs T M (2 ^ c) (nL T M) = chartF E B ⟨false, H, 0⟩)
    (hc1 : outB R ord xs T M (2 ^ c) (nL T M + 1) = chartF E B ⟨false, H + 1, 0⟩)
    (hc2 : outB R ord xs T M (2 ^ c) (nL T M + 2) = chartF E B ⟨false, H + 2, 0⟩)
    (hc3 : outB R ord xs T M (2 ^ c) (nL T M + 3) = chartF E B ⟨false, H + 4, 0⟩)
    (hc4 : outB R ord xs T M (2 ^ c) (nL T M + 4) = chartF E B ⟨false, H + 1, 2 ^ (P - 1)⟩)
    (hY : outB R ord xs T M (2 ^ c) (oYB T M (s + 2)) = chartF E B ⟨false, H + 2 ^ (s + 2), 0⟩)
    (hM : outB R ord xs T M (2 ^ c) (oMB T M (s + 2)) =
      chartF E B ⟨false, H + 2 ^ (s + 2), 2 ^ (P - 2 ^ (s + 2))⟩)
    (hYin : 0 < s → xs (iY T M (s - 1)) = chartF E B ⟨false, H + 2 ^ (s + 2), 0⟩) :
    (stepFB T M s).holdsMSB (1 + E + P)
        (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i) ↔
      xs (iY T M s) = chartF E B ⟨false, H + 2 * 2 ^ (s + 2), 0⟩ ∧
        xs (iZ T M s) = chartF E B ⟨false, H, 2 ^ (P - 2 ^ (s + 2))⟩ := by
  have hE2 := hp.E2; have hh := hp.hH; have hb := hp.hB; have hpp := hp.hP
  have h8 := hp.H8; have hH8 := hp.H_ge; have hcc := hp.hc; have hEH := hp.HE; have hE4 := hp.hE
  have hD4 : 4 ≤ 2 ^ (s + 2) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ s + 2 by omega); simpa using this
  have hDm : 2 ^ (s + 2) % 4 = 0 := by rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 from rfl]; omega
  have hs0D : s = 0 → 2 ^ (s + 2) = 4 := by intro h; subst h; rfl
  have hx1 : (H + 1) ^^^ H = 1 := by rw [hh]; simpa using pow_pow_xor (x := E - 1) (y := 0) (by omega)
  have hx2 : (H + 2) ^^^ H = 2 := by rw [hh]; simpa using pow_pow_xor (x := E - 1) (y := 1) (by omega)
  have hx4 : (H + 4) ^^^ H = 4 := by rw [hh]; simpa using pow_pow_xor (x := E - 1) (y := 2) (by omega)
  have hOR : fO (fX ⟨false, H + 1, 0⟩ ⟨false, H, 0⟩) (fO (fX ⟨false, H + 2, 0⟩ ⟨false, H, 0⟩)
      (fX ⟨false, H + 4, 0⟩ ⟨false, H, 0⟩)) = ⟨false, 7, 0⟩ := by
    simp [fX, fO, hx1, hx2, hx4]
  generalize 2 ^ (s + 2) = D at *
  have hP1 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hP4 : 2 ^ P = 4 * 2 ^ (P - 2) := by
    rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
  have hP2 := Nat.one_le_two_pow (n := P - 2)
  have hAD : 2 ^ D * 2 ^ (P - D) = 2 ^ P := by rw [← Nat.pow_add]; congr 1; omega
  have hDD : 2 ^ D * 2 ^ (P - 2 * D) = 2 ^ (P - D) := by rw [← Nat.pow_add]; congr 1; omega
  have hPA : 2 ^ (P - D) < 2 ^ P := Nat.pow_lt_pow_right (by decide) (by omega)
  have hPB : 2 ^ (P - 2 * D) < 2 ^ (P - D) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hA2 : 2 ^ (P - D) * 2 ≤ 2 ^ P := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hq2 : Ch P E 0 ⟨false, 1, 0⟩ :=
    ⟨rfl, Nat.zero_le _, by show 1 < 2 ^ (E - 1) + 0; rw [← hh]; omega, Nat.two_pow_pos P⟩
  have hq3 : Ch P E 0 ⟨false, 1, 2 ^ (P - 1)⟩ :=
    ⟨rfl, Nat.zero_le _, by show 1 < 2 ^ (E - 1) + 0; rw [← hh]; omega,
      show 2 ^ (P - 1) < 2 ^ P by omega⟩
  -- the outputs of step `s`
  have o0 : outB R ord xs T M (2 ^ c) (oBB T M s) = reluS (xs (iY T M s)) := by
    have := outB_step R ord xs T M (2 ^ c) s 0 (by omega); simp only [Nat.add_zero] at this
    rw [this]; exact gS_copy R hE2 (hord _) hd2 xs hwf _ hdY
  have o1 : outB R ord xs T M (2 ^ c) (oBB T M s + 1) = reluS (xs (iZ T M s)) := by
    rw [outB_step R ord xs T M _ s 1 (by omega)]; exact gS_copy R hE2 (hord _) hd2 xs hwf _ hdZ
  have o2 : ∀ y : Flt, xs (iY T M s) = chartF E B y → Ch P E B y → y.e + 1 < H + B →
      outB R ord xs T M (2 ^ c) (oBB T M s + 2) = chartF E B ⟨false, y.e + 1, y.k⟩ := by
    intro y hy hyc he
    rw [outB_step R ord xs T M _ s 2 (by omega)]
    exact gS_scale0 R hE2 (hord _) hd2 xs hwf 2 _ hdY ⟨false, 1, 0⟩ y _ hy hq2 (by simp [val])
      hyc (hp.ch rfl (by omega) he hyc.2.2.2) (by simp only [val, Nat.pow_succ]; grind)
  have o3a : ∀ y : Flt, xs (iY T M s) = chartF E B y → Ch P E B y → y.e + 1 < H + B →
      y.k % 4 = 0 → 3 * y.k < 2 ^ P →
      outB R ord xs T M (2 ^ c) (oBB T M s + 3) =
        chartF E B ⟨false, y.e + 1, 2 ^ (P - 1) + 3 * y.k / 2⟩ := by
    intro y hy hyc he hk4 hk3
    rw [outB_step R ord xs T M _ s 3 (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, y.k = 2 * j := ⟨y.k / 2, by omega⟩
    exact gS_scale0 R hE2 (hord _) hd2 xs hwf 3 _ hdY ⟨false, 1, 2 ^ (P - 1)⟩ y _ hy hq3
      (by simp only [val]; omega) hyc (hp.ch rfl (by omega) he (by omega))
      (by simp only [val, Nat.pow_succ]; rw [hj, show 3 * (2 * j) / 2 = 3 * j by omega, hP1]; grind)
  have o3b : ∀ y : Flt, xs (iY T M s) = chartF E B y → Ch P E B y → y.e + 2 < H + B →
      y.k % 4 = 0 → ¬ 3 * y.k < 2 ^ P →
      outB R ord xs T M (2 ^ c) (oBB T M s + 3) =
        chartF E B ⟨false, y.e + 2, (3 * y.k - 2 ^ P) / 4⟩ := by
    intro y hy hyc he hk4 hk3
    rw [outB_step R ord xs T M _ s 3 (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, y.k = 4 * j := ⟨y.k / 4, by omega⟩
    have hkw := hyc.2.2.2
    exact gS_scale0 R hE2 (hord _) hd2 xs hwf 3 _ hdY ⟨false, 1, 2 ^ (P - 1)⟩ y _ hy hq3
      (by simp only [val]; omega) hyc (hp.ch rfl (by omega) he (by omega))
      (by
        simp only [val, Nat.pow_add]
        rw [hj, hP4, show (3 * (4 * j) - 4 * 2 ^ (P - 2)) / 4 = 3 * j - 2 ^ (P - 2) by omega,
          show 4 * 2 ^ (P - 2) + (3 * j - 2 ^ (P - 2)) = 3 * 2 ^ (P - 2) + 3 * j by omega]
        grind)
  have o4z : xs (iY T M s) = chartF E B ⟨false, H, 0⟩ →
      outB R ord xs T M (2 ^ c) (oBB T M s + 4) = chartF E B ⟨false, H + 1, 0⟩ := by
    intro hy
    rw [outB_step R ord xs T M _ s 4 (by omega)]
    exact gS_addB R hE2 (hord _) hd2 xs hwf (2 ^ c) _ hdY ⟨false, H, 0⟩ _ _ hy
      (hp.ch rfl (by omega) (by omega) (Nat.two_pow_pos P)) hp.valH0
      (hp.ch rfl (by omega) (by omega) (Nat.two_pow_pos P))
      (hp.ch rfl (by omega) (by omega) (Nat.two_pow_pos P))
      (by simp only [val, Nat.pow_succ]; grind)
  have o5 : xs (iZ T M s) = chartF E B ⟨false, H, 2 ^ (P - D)⟩ →
      outB R ord xs T M (2 ^ c) (oBB T M s + 5) =
        chartF E B ⟨false, H + D, 2 ^ (P - D) + 2 ^ (P - 2 * D)⟩ := by
    intro hz
    have hzc : Ch P E B ⟨false, H, 2 ^ (P - D)⟩ := hp.ch rfl (by omega) (by omega) hPA
    have hzw : Ch P E B ⟨false, H + D, 2 ^ (P - D) + 2 ^ (P - 2 * D)⟩ :=
      hp.ch rfl (by omega) (by omega) (by omega)
    rw [outB_step R ord xs T M _ s 5 (by omega)]
    by_cases hs : s = 0
    · subst hs
      have hD : D = 4 := hs0D rfl
      subst hD
      exact gS_addB R hE2 (hord _) hd2 xs hwf (16 * 2 ^ c) _ hdZ ⟨false, H + 4, 0⟩ _ _ hz
        (hp.ch rfl (by omega) (by omega) (Nat.two_pow_pos P))
        (hp.valH 4 0 16 (by simp only [Nat.reducePow]; omega)) hzc hzw
        (by simp only [val, Nat.pow_add]; grind)
    · have hy := hYin (by omega)
      show paperNeuronGS R _ (if s = 0 then _ else _) xs = _
      rw [ifN hs]
      exact gS_add R hE2 (hord _) xs hwf _ _ (by unfold iY iZ; omega) hdY' hdZ _ _ _ hy hz
        (hp.ch rfl (by omega) (by omega) (Nat.two_pow_pos P)) hzc hzw
        (by simp only [val, Nat.pow_add]; grind)
  -- the atoms
  have w00 : Flt.wf P E ⟨false, 0, 0⟩ := ⟨Nat.two_pow_pos E, Nat.two_pow_pos P⟩
  have wC : Flt.wf P E ⟨false, H, 0⟩ := fwf (by omega) (Nat.two_pow_pos P)
  have wY0 : Flt.wf P E ⟨false, H + 1, 0⟩ := fwf (by omega) (Nat.two_pow_pos P)
  have wY1 : Flt.wf P E ⟨false, H + 2, 0⟩ := fwf (by omega) (Nat.two_pow_pos P)
  have wY2 : Flt.wf P E ⟨false, H + 4, 0⟩ := fwf (by omega) (Nat.two_pow_pos P)
  have wM0 : Flt.wf P E ⟨false, H + 1, 2 ^ (P - 1)⟩ := fwf (by omega) (by omega)
  have wM : Flt.wf P E ⟨false, H + D, 2 ^ (P - D)⟩ := fwf (by omega) hPA
  have wYk : Flt.wf P E ⟨false, H + D, 0⟩ := fwf (by omega) (Nat.two_pow_pos P)
  have wY : (wF (encB hp) (reluS (xs (iY T M s)))).wf P E := wF_wf _ (reluS_wf (hwf _ hdY))
  have wZ : (wF (encB hp) (reluS (xs (iZ T M s)))).wf P E := wF_wf _ (reluS_wf (hwf _ hdZ))
  have r0 := rep_var (P := P) (encB hp) (outB R ord xs T M (2 ^ c)) (oBB T M s)
  rw [o0] at r0
  have r1 := rep_var (P := P) (encB hp) (outB R ord xs T M (2 ^ c)) (oBB T M s + 1)
  rw [o1] at r1
  have rc0 := rep_cB hp hc0
  have rc1 := rep_cB hp hc1
  have rc2 := rep_cB hp hc2
  have rc3 := rep_cB hp hc3
  have rc4 := rep_cB hp hc4
  have rY := rep_cB hp hY
  have rM := rep_cB hp hM
  have rz : Rep P E (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i) (.const 0)
      ⟨false, 0, 0⟩ := rep_const (Nat.two_pow_pos P)
  have r3 : Rep P E (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i) (.const 3)
      ⟨false, 0, 3⟩ := rep_const (by omega)
  simp only [stepFB, holdsMSB_conj]
  rw [eq_rep (rep_and r0 rc0) rc0 (fA_wf wC) wC,
    eq_rep (rep_and r0 (rep_or (rep_xor rc1 rc0) (rep_or (rep_xor rc2 rc0) (rep_xor rc3 rc0)))) rz
      (fA_wf (fO_wf (fX_wf wY0 wC) (fO_wf (fX_wf wY1 wC) (fX_wf wY2 wC)))) w00,
    eq_rep (rep_and r0 r3) rz (fA_wf (fwf (by omega) (by omega))) w00,
    eq_rep r1 (rep_xor (rep_xor rM rY) rc0) wZ (fX_wf (fX_wf wM wYk) wC), hOR]
  have hZimg : fX (fX ⟨false, H + D, 2 ^ (P - D)⟩ ⟨false, H + D, 0⟩) ⟨false, H, 0⟩ =
      ⟨false, H, 2 ^ (P - D)⟩ := by simp [fX]
  rw [hZimg]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    generalize hyv : wF (encB hp) (reluS (xs (iY T M s))) = y at h1 h2 h3 h4 h6 r0 wY
    have hHy : H ≤ y.e := by
      have := congrArg Flt.e h1
      simp only [fA] at this
      rw [hh] at this ⊢; exact le_of_and_pow this
    obtain ⟨hYf, hys⟩ := hp.relu_inv (hwf _ hdY) hyv (by omega)
    have hyc : Ch P E B y := hp.ch_of (by rw [← hYf]; exact hwf _ hdY) hys
    have he8 : y.e % 8 = 0 := by
      have := congrArg Flt.e h2
      simp only [fA] at this
      have h7 := Nat.and_two_pow_sub_one_eq_mod y.e 3
      rw [show 2 ^ 3 - 1 = 7 from rfl] at h7
      omega
    have hk4 : y.k % 4 = 0 := by rw [← and3]; simpa [fA] using congrArg Flt.k h3
    have hyb := hyc.2.2.1
    rw [← hh] at hyb
    have hyH : y.e + 8 ≤ H + B + c := by omega
    have hykP := hyc.2.2.2
    have hyE : y.e + 2 < 2 ^ E := by omega
    have wy : Flt.wf P E y := ⟨by omega, hykP⟩
    have hk0 : y.k = 0 := by
      have r2 := rep_cB hp (o2 y hYf hyc (by omega))
      by_cases hk3 : 3 * y.k < 2 ^ P
      · have r3' := rep_cB hp (o3a y hYf hyc (by omega) hk4 hk3)
        rw [eq_rep (rep_xor r3' r2) (rep_xor rc4 rc1) (fX_wf (fwf (by omega) (by omega))
          (fwf (by omega) hyc.2.2.2)) (fX_wf wM0 wY0)] at h4
        have := congrArg Flt.k h4
        simp only [fX, Nat.xor_zero] at this
        rw [xor_top (by omega) (by omega)] at this
        have := xor_zero_eq (show 3 * y.k / 2 ^^^ y.k = 0 by omega)
        omega
      · exfalso
        have r3' := rep_cB hp (o3b y hYf hyc (by omega) hk4 hk3)
        rw [eq_rep (rep_xor r3' r2) (rep_xor rc4 rc1) (fX_wf (fwf (by omega) (by omega))
          (fwf (by omega) hyc.2.2.2)) (fX_wf wM0 wY0)] at h4
        have := congrArg Flt.e h4
        simp only [fX, Nat.xor_self] at this
        have := xor_zero_eq this
        omega
    have hyeq : y = ⟨false, y.e, 0⟩ := by
      rw [show y = ⟨y.s, y.e, y.k⟩ from rfl, hys, hk0]
    have hYf' : xs (iY T M s) = chartF E B ⟨false, y.e, 0⟩ := by rw [hYf]; exact congrArg _ hyeq
    obtain ⟨hZf, -⟩ := hp.relu_inv (hwf _ hdZ) h5 (by show H ≠ 0; omega)
    have r5 := rep_cB hp (o5 hZf)
    by_cases he0 : y.e = H
    · exfalso
      have r4 := rep_cB hp (o4z (by rw [hYf', he0]))
      rw [eq_rep (rep_xor r4 r0) (rep_xor r5 rM) (fX_wf wY0 wy)
        (fX_wf (fwf (by omega) (by omega)) wM)] at h6
      have := congrArg Flt.e h6
      simp only [fX, Nat.xor_self] at this
      rw [he0, hx1] at this
      omega
    · have r4 := rep_cB hp (outB_YC hp R T M d ord xs s (y.e - H) hd2 hord hwf hdY
        (by rw [hYf', show H + (y.e - H) = y.e by omega]) (by omega) (by omega) (by omega))
      rw [eq_rep (rep_xor r4 r0) (rep_xor r5 rM)
        (fX_wf (fwf (by omega) (Nat.pow_lt_pow_right (by decide) (by omega))) wy)
        (fX_wf (fwf (by omega) (by omega)) wM)] at h6
      have := congrArg Flt.k h6
      simp only [fX, hk0, Nat.xor_zero] at this
      rw [pow_pow_xor (by omega)] at this
      have h2 := congrArg (fun x => x.testBit (P - 2 * D)) this
      simp [Nat.testBit_two_pow] at h2
      refine ⟨?_, hZf⟩
      rw [hYf', show y.e = H + 2 * D by omega]
  · rintro ⟨hYv, hZv⟩
    have hy : wF (encB hp) (reluS (xs (iY T M s))) = ⟨false, H + 2 * D, 0⟩ := by
      rw [hYv, chart_relu rfl, hp.wF_cB]
    have hz : wF (encB hp) (reluS (xs (iZ T M s))) = ⟨false, H, 2 ^ (P - D)⟩ := by
      rw [hZv, chart_relu rfl, hp.wF_cB]
    rw [hy] at r0 ⊢
    rw [hz]
    have hYc : Ch P E B ⟨false, H + 2 * D, 0⟩ := hp.ch rfl (by omega) (by omega) (Nat.two_pow_pos P)
    have hand : (H + 2 * D) &&& H = H := by
      have : 2 * D < 2 ^ (E - 1) := by rw [← hh]; omega
      rw [hh]; exact and_top this
    have h7 : (H + 2 * D) &&& 7 = 0 := by
      have := Nat.and_two_pow_sub_one_eq_mod (H + 2 * D) 3
      rw [show 2 ^ 3 - 1 = 7 from rfl] at this
      rw [this]; omega
    refine ⟨by simp [fA, hand], by simp [fA, h7], by simp [fA], ?_, rfl, ?_⟩
    · have r2 := rep_cB hp (o2 _ hYv hYc (by show H + 2 * D + 1 < H + B; omega))
      have r3' := rep_cB hp (o3a _ hYv hYc (by show H + 2 * D + 1 < H + B; omega) rfl
        (by show 3 * 0 < 2 ^ P; rw [Nat.mul_zero]; exact Nat.two_pow_pos P))
      rw [eq_rep (rep_xor r3' r2) (rep_xor rc4 rc1)
        (fX_wf (fwf (by show H + 2 * D + 1 < 2 ^ E; omega)
          (by show 2 ^ (P - 1) + 3 * 0 / 2 < 2 ^ P; omega))
        (fwf (by show H + 2 * D + 1 < 2 ^ E; omega) (Nat.two_pow_pos P))) (fX_wf wM0 wY0)]
      simp [fX]
    · have r4 := rep_cB hp (outB_YC hp R T M d ord xs s (2 * D) hd2 hord hwf hdY hYv
        (by omega) (by omega) (by omega))
      have r5 := rep_cB hp (o5 hZv)
      rw [eq_rep (rep_xor r4 r0) (rep_xor r5 rM)
        (fX_wf (fwf (by omega) (Nat.pow_lt_pow_right (by decide) (by omega)))
          (fwf (by omega) (Nat.two_pow_pos P)))
        (fX_wf (fwf (by omega) (by omega)) wM)]
      simp only [fX, Nat.xor_self, Nat.xor_zero, Bool.xor_self]
      rw [pow_pow_xor (by omega)]

end BiasedMSB

end QFnnReach
