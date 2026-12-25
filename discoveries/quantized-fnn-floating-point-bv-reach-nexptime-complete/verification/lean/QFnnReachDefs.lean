/-!
# Definitions: floating-point words, BV specifications, FNN instances, tiling,
and the reduction `reduce`.
-/

namespace QFnnReach

/-- A float `(-1)^s * 2^e * (1 + k / 2^p)` (positive normal floats with unbiased exponent). -/
structure Flt where
  s : Bool
  e : Nat
  k : Nat
deriving DecidableEq, Repr

/-- Representable in the format with mantissa width `p` and exponent width `E`. -/
def Flt.wf (p E : Nat) (x : Flt) : Prop := x.e < 2 ^ E ∧ x.k < 2 ^ p

/-- Absolute value times `2^p`. -/
def val (p : Nat) (x : Flt) : Nat := 2 ^ x.e * (2 ^ p + x.k)

/-- The word `s e_0 ... e_{E-1} m_1 ... m_p` of a float: index `0` is the sign, index
`i ∈ [1, E]` is exponent bit `i-1` (LSB first), index `E + j` (`j ∈ [1, p]`) is the mantissa
bit of weight `2^-j`, i.e. bit `p - j` of `k`. -/
def bit (p E : Nat) (x : Flt) (i : Nat) : Bool :=
  if i = 0 then x.s else if i ≤ E then x.e.testBit (i - 1)
  else if i ≤ E + p then x.k.testBit (E + p - i) else false

/-- BV terms. -/
inductive Term
  | var (v : Nat)
  | const (c : Nat)
  | not (t : Term)
  | and (a b : Term)
  | or (a b : Term)

/-- BV formulas. -/
inductive Fml
  | eq (a b : Term)
  | neg (f : Fml)
  | conj (f g : Fml)

/-- Bit `i` of a term under a bit-valuation `σ v i` of the variables. -/
def Term.ev (σ : Nat → Nat → Bool) (i : Nat) : Term → Bool
  | .var v => σ v i
  | .const c => c.testBit i
  | .not t => !(t.ev σ i)
  | .and a b => a.ev σ i && b.ev σ i
  | .or a b => a.ev σ i || b.ev σ i

/-- Semantics of formulas on words of length `l`. -/
def Fml.holds (l : Nat) (σ : Nat → Nat → Bool) : Fml → Prop
  | .eq a b => ∀ i, i < l → a.ev σ i = b.ev σ i
  | .neg f => ¬ f.holds l σ
  | .conj f g => f.holds l σ ∧ g.holds l σ

/-- One-layer ReLU neurons with weights in `{0,1}` and bias `0`:
`copy v = relu(1*x_v + 0)`, `add v w = relu(1*x_v + 1*x_w + 0)`. -/
inductive Neuron
  | copy (v : Nat)
  | add (v w : Nat)

/-- Any floating-point arithmetic (rounding + ReLU) that is exact on representable results. -/
structure Arith (p E : Nat) where
  addR : Flt → Flt → Flt
  copyR : Flt → Flt
  add_exact : ∀ x y z : Flt, x.s = false → y.s = false → z.s = false → z.wf p E →
    val p z = val p x + val p y → addR x y = z
  copy_exact : ∀ x : Flt, x.s = false → x.wf p E → copyR x = x

def Neuron.eval {p E : Nat} (A : Arith p E) (xs : Nat → Flt) : Neuron → Flt
  | .copy v => A.copyR (xs v)
  | .add v w => A.addR (xs v) (xs w)

/-- Value of the `v`-th output neuron. -/
def outputs {p E : Nat} (A : Arith p E) (net : List Neuron) (xs : Nat → Flt) (v : Nat) : Flt :=
  match net[v]? with
  | some nu => nu.eval A xs
  | none => ⟨false, 0, 0⟩

/-- A `Reach(F, BV)` instance: format `(p, E)`, `d` inputs, input spec, network, output spec. -/
structure Inst where
  p : Nat
  E : Nat
  d : Nat
  phi1 : Fml
  net : List Neuron
  phi2 : Fml

def Inst.Sat (I : Inst) (A : Arith I.p I.E) : Prop :=
  ∃ xs : Nat → Flt, (∀ v, v < I.d → (xs v).wf I.p I.E) ∧
    I.phi1.holds (1 + I.E + I.p) (fun v i => bit I.p I.E (xs v) i) ∧
    I.phi2.holds (1 + I.E + I.p) (fun v i => bit I.p I.E (outputs A I.net xs v) i)

/-- Exponential square tiling with a first-row prefix. -/
structure TilingInst where
  T : Nat
  n : Nat
  H : Nat → Nat → Bool
  V : Nat → Nat → Bool
  init : List Nat

def TilingInst.wf (I : TilingInst) : Prop :=
  I.init.length ≤ 2 ^ I.n ∧ ∀ t ∈ I.init, t < I.T

def TilingInst.Solvable (I : TilingInst) : Prop :=
  ∃ τ : Nat → Nat → Nat, (∀ r c, r < 2 ^ I.n → c < 2 ^ I.n → τ r c < I.T) ∧
    (∀ c (h : c < I.init.length), τ 0 c = I.init[c]) ∧
    (∀ r c, r < 2 ^ I.n → c + 1 < 2 ^ I.n → I.H (τ r c) (τ r (c + 1)) = true) ∧
    (∀ r c, r + 1 < 2 ^ I.n → c < 2 ^ I.n → I.V (τ r c) (τ (r + 1) c) = true)

/-! ## The reduction -/

/-- Mask of the sign and exponent fields (word indices `0..E`). -/
def LOW (E : Nat) : Nat := 2 ^ (E + 1) - 1

def Term.xor (a b : Term) : Term := .or (.and a (.not b)) (.and (.not a) b)

/-- `A ≡ B`: equality on all mantissa positions, `(A | LOW) = (B | LOW)`. -/
def eqM (E : Nat) (a b : Term) : Fml := .eq (.or a (.const (LOW E))) (.or b (.const (LOW E)))

def trueF : Fml := .eq (.const 0) (.const 0)

def Fml.all : List Fml → Fml
  | [] => trueF
  | f :: fs => .conj f (Fml.all fs)

def allRange (n : Nat) (f : Nat → Fml) : Fml := Fml.all ((List.range n).map f)

def Term.orAll : List Term → Term
  | [] => .const 0
  | t :: ts => .or t (Term.orAll ts)

def orRange (n : Nat) (f : Nat → Term) : Term := Term.orAll ((List.range n).map f)

/-- Shift pair `SP(A, A', d, HEAD, TAIL)` with the shift neuron at output `z`. -/
def spF (E a a' z : Nat) (head tail : Term) : Fml :=
  .conj (eqM E (.and (.var a') tail) (.const 0))
        (eqM E (.and (.var z) (.not head)) (.and (.var a) (.not head)))

/-- Exponents of the pinned power-of-two inputs `X_a`:
`i = 0,1,2,3 ↦ 1, W, N, p`; `i = 4 + c ↦ c + 1`. -/
def mkExp (n i : Nat) : Nat :=
  if i = 0 then 1 else if i = 1 then 2 ^ n else if i = 2 then 4 ^ n
  else if i = 3 then 4 ^ n + 2 ^ n else i - 3

/-! Input layout (`M = m + 4` markers):
`0 = J`, `1 = U_H`, `2 = U_H'`, `3 = U_P`, `4 = U_P'`, `5 = R`, `6 = R'`,
`7+3t = T_t`, `8+3t = Th_t`, `9+3t = Tv_t` (`t < T`), `7+3T+i = X_{mkExp i}` (`i < M`).
Output layout (`d = 7+3T+M` inputs): `v < d` copy of input `v`; `d+i` marker `X_{mkExp i} + J`;
`d+M` = `X_1 + U_H'`, `d+M+1` = `X_1 + U_P'`, `d+M+2` = `X_W + R'`,
`d+M+3+2t` = `X_1 + Th_t`, `d+M+4+2t` = `X_W + Tv_t`. -/

/-- Input spec: `J = 1.0`, free inputs have sign 0 and exponent 0, `X_a = 2^a`. -/
def phi1F (T M E : Nat) (ex : Nat → Nat) : Fml :=
  .conj (.eq (.var 0) (.const 0))
    (.conj (allRange (6 + 3 * T) (fun u => .eq (.and (.var (u + 1)) (.const (LOW E))) (.const 0)))
      (allRange M (fun i => .eq (.var (7 + 3 * T + i)) (.const (2 * ex i)))))

def netFn (T M v : Nat) : Neuron :=
  if v < 7 + 3 * T + M then .copy v
  else if v < 7 + 3 * T + M + M then .add (7 + 3 * T + (v - (7 + 3 * T + M))) 0
  else if v = 7 + 3 * T + M + M then .add (7 + 3 * T) 2
  else if v = 7 + 3 * T + M + M + 1 then .add (7 + 3 * T) 4
  else if v = 7 + 3 * T + M + M + 2 then .add (7 + 3 * T + 1) 6
  else if (v - (7 + 3 * T + M + M + 3)) % 2 = 0 then
    .add (7 + 3 * T) (8 + 3 * ((v - (7 + 3 * T + M + M + 3)) / 2))
  else .add (7 + 3 * T + 1) (9 + 3 * ((v - (7 + 3 * T + M + M + 3)) / 2))

def netL (T M : Nat) : List Neuron :=
  (List.range (7 + 3 * T + M + M + 3 + 2 * T)).map (netFn T M)

/-- Output spec (§2, items 1-4). `D = 7+3T+M` is the first marker output, `Z = D+M` the first
shift output. -/
def phi2F (T E D Z : Nat) (H V : Nat → Nat → Bool) (init : List Nat) : Fml :=
  let o := Term.var
  let mk := fun i => Term.var (D + i)
  .conj (.conj (spF E 1 2 Z (mk 0) (mk 3)) (eqM E (Term.xor (o 1) (o 2)) (mk 1)))
  (.conj (.conj (spF E 3 4 (Z + 1) (mk 0) (mk 3)) (eqM E (Term.xor (o 3) (o 4)) (Term.xor (mk 2) (mk 3))))
  (.conj (.conj (spF E 5 6 (Z + 2) (o 1) (o 3))
           (.conj (eqM E (o 5) (.or (o 6) (mk 2))) (eqM E (.and (o 5) (o 3)) (.const 0))))
  (.conj (eqM E (.or (orRange T (fun s => o (7 + 3 * s))) (o 3)) (.not (.const 0)))
  (.conj (allRange T (fun t =>
      .conj (eqM E (.and (o (7 + 3 * t)) (o 3)) (.const 0))
        (.conj (spF E (7 + 3 * t) (8 + 3 * t) (Z + 3 + 2 * t) (mk 0) (mk 3))
               (spF E (7 + 3 * t) (9 + 3 * t) (Z + 4 + 2 * t) (o 1) (o 3)))))
  (.conj (allRange T (fun t => allRange T (fun s =>
      .conj (if t = s then trueF else eqM E (.and (o (7 + 3 * t)) (o (7 + 3 * s))) (.const 0))
        (.conj (if H t s = true then trueF else
                  eqM E (.and (.and (o (7 + 3 * t)) (o (8 + 3 * s))) (.not (o 5))) (.const 0))
               (if V t s = true then trueF else
                  eqM E (.and (o (7 + 3 * t)) (o (9 + 3 * s))) (.const 0))))))
  (allRange init.length (fun c =>
      eqM E (.and (o (7 + 3 * init.getD c 0)) (mk (4 + c))) (mk (4 + c)))))))))

/-- The reduction: `W = 2^n`, `N = 4^n`, `p = 4^n + 2^n`, `E = 2n + 2`. -/
def reduce (I : TilingInst) : Inst where
  p := 4 ^ I.n + 2 ^ I.n
  E := 2 * I.n + 2
  d := 7 + 3 * I.T + (I.init.length + 4)
  phi1 := phi1F I.T (I.init.length + 4) (2 * I.n + 2) (mkExp I.n)
  net := netL I.T (I.init.length + 4)
  phi2 := phi2F I.T (2 * I.n + 2) (7 + 3 * I.T + (I.init.length + 4))
            (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4)) I.H I.V I.init

end QFnnReach
