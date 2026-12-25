import QFnnReach
import QFnnReachOut

/-!
# The paper's quantised-FNN semantics (arXiv:2605.29537 §2)

Operations are `x ∘_F y := r(x ∘ y)`: the exact dyadic result is rounded once by a rounding map
`r`. A neuron computes `relu_F(w ·_F x +_F b)` with the dot product as a left fold
`acc_{j+1} = acc_j +_F (r(w_j) ·_F x_j)`, `acc_0 = r(0)`, over an arbitrary column order.
The only hypothesis on `r` is that it fixes representable values.
-/

namespace QFnnReach

/-- Floats plus an explicit zero. -/
inductive FZ
  | zero
  | f (x : Flt)
deriving DecidableEq

def FZ.wf (p E : Nat) : FZ → Prop
  | .zero => True
  | .f x => x.wf p E

/-- Numerator of the exact value over `2^p`: `(-1)^s 2^e (2^p + k)`. -/
def FZ.num (p : Nat) : FZ → Int
  | .zero => 0
  | .f x => if x.s then -((val p x : Nat) : Int) else ((val p x : Nat) : Int)

/-- Exact dyadic value `(num, sh)` meaning `num / 2^sh`. -/
def FZ.dval (p : Nat) (z : FZ) : Int × Nat := (z.num p, p)

/-- The word of an `FZ`; `zero` is the all-zero word (= the word of `⟨false, 0, 0⟩`). -/
def FZ.word (p E : Nat) : FZ → Nat → Bool
  | .zero => fun _ => false
  | .f x => bit p E x

def FZ.toFlt : FZ → Flt
  | .zero => ⟨false, 0, 0⟩
  | .f x => x

/-- Exact dyadic sum and product. -/
def dadd (a b : Int × Nat) : Int × Nat := (a.1 * 2 ^ b.2 + b.1 * 2 ^ a.2, a.2 + b.2)
def dmul (a b : Int × Nat) : Int × Nat := (a.1 * b.1, a.2 + b.2)

/-- A rounding map that fixes every representable value (and is arbitrary otherwise). -/
structure PaperArith (p E : Nat) where
  r : Int → Nat → FZ
  fix : ∀ (num : Int) (sh : Nat) (z : FZ), z.wf p E → num * 2 ^ p = z.num p * 2 ^ sh → r num sh = z

namespace PaperArith
variable {p E : Nat} (R : PaperArith p E)
def rd (q : Int × Nat) : FZ := R.r q.1 q.2
/-- `a +_F b`. -/
def addF (a b : FZ) : FZ := R.rd (dadd (a.dval p) (b.dval p))
/-- `a ·_F b`. -/
def mulF (a b : FZ) : FZ := R.rd (dmul (a.dval p) (b.dval p))
/-- Quantisation of an integer weight or bias. -/
def quant (c : Int) : FZ := R.r c 0
end PaperArith

def reluF : FZ → FZ
  | .zero => .zero
  | .f x => if x.s then .zero else .f x

/-- Row `j` of the one-layer weight matrix of `reduce I`: the copy row of `v` has a single `1`
at column `v`; the `add v w` row has `1`s at columns `v` and `w`. All biases are `0`. -/
def Neuron.wt : Neuron → Nat → Int
  | .copy v, j => if j = v then 1 else 0
  | .add v w, j => (if j = v then 1 else 0) + (if j = w then 1 else 0)

def Neuron.bias (_ : Neuron) : Int := 0

/-- Paper neuron: `relu_F((fold over cols of acc +_F r(w_j) ·_F x_j) +_F r(bias))`. -/
def paperNeuron {p E : Nat} (R : PaperArith p E) (cols : List Nat) (nu : Neuron)
    (xs : Nat → Flt) : FZ :=
  reluF (R.addF (cols.foldl (fun acc j => R.addF acc (R.mulF (R.quant (nu.wt j)) (.f (xs j))))
    (R.quant 0)) (R.quant nu.bias))

/-- Outputs; neuron `v` sums its columns in the order `ord v`. -/
def paperOutputs {p E : Nat} (R : PaperArith p E) (ord : Nat → List Nat) (net : List Neuron)
    (xs : Nat → Flt) (v : Nat) : FZ :=
  match net[v]? with
  | some nu => paperNeuron R (ord v) nu xs
  | none => .zero

/-- `Inst.Sat` with the outputs computed by the paper semantics, column order `ord`. -/
def Inst.SatPaperOrd (I : Inst) (R : PaperArith I.p I.E) (ord : Nat → List Nat) : Prop :=
  ∃ xs : Nat → Flt, (∀ v, v < I.d → (xs v).wf I.p I.E) ∧
    I.phi1.holds (1 + I.E + I.p) (fun v i => bit I.p I.E (xs v) i) ∧
    I.phi2.holds (1 + I.E + I.p) (fun v i => (paperOutputs R ord I.net xs v).word I.p I.E i)

/-- Standard left fold over columns `0, 1, ..., d-1`. -/
def Inst.SatPaper (I : Inst) (R : PaperArith I.p I.E) : Prop :=
  I.SatPaperOrd R (fun _ => List.range I.d)

/-! ## Exactness of the elementary operations -/

section Exact
variable {p E : Nat} (R : PaperArith p E)

def one : Flt := ⟨false, 0, 0⟩

theorem num_pos {x : Flt} (h : x.s = false) : (FZ.f x).num p = ((val p x : Nat) : Int) := by
  simp [FZ.num, h]

theorem quant_zero : R.quant 0 = .zero := R.fix 0 0 .zero trivial (by simp [FZ.num])

theorem quant_one : R.quant 1 = .f one :=
  R.fix 1 0 (.f one) ⟨Nat.two_pow_pos E, Nat.two_pow_pos p⟩
    (by rw [num_pos rfl]; simp [val, one])

theorem mulF_zero (a : FZ) : R.mulF .zero a = .zero :=
  R.fix _ _ .zero trivial (by simp [dmul, FZ.dval, FZ.num])

theorem mulF_one {x : Flt} (hx : x.wf p E) : R.mulF (.f one) (.f x) = .f x := by
  apply R.fix _ _ (.f x) hx
  simp only [dmul, FZ.dval]
  rw [num_pos rfl, Int.pow_add]
  simp only [val, one]
  push_cast
  grind

theorem addF_zero {a : FZ} (ha : a.wf p E) : R.addF a .zero = a := by
  apply R.fix _ _ a ha
  simp only [dadd, FZ.dval, FZ.num]
  rw [Int.pow_add]; grind

theorem zero_addF {a : FZ} (ha : a.wf p E) : R.addF .zero a = a := by
  apply R.fix _ _ a ha
  simp only [dadd, FZ.dval, FZ.num]
  rw [Int.pow_add]; grind

theorem addF_exact {a b c : FZ} (hc : c.wf p E) (h : c.num p = a.num p + b.num p) :
    R.addF a b = c := by
  apply R.fix _ _ c hc
  simp only [dadd, FZ.dval]
  rw [Int.pow_add, h]; grind

theorem addF_pos {x y z : Flt} (hx : x.s = false) (hy : y.s = false) (hz : z.s = false)
    (hzw : z.wf p E) (h : val p z = val p x + val p y) : R.addF (.f x) (.f y) = .f z := by
  apply addF_exact R (c := .f z) hzw
  rw [num_pos hx, num_pos hy, num_pos hz, h]
  push_cast; rfl

/-- One step of the dot-product fold. -/
def stepF (nu : Neuron) (xs : Nat → Flt) (acc : FZ) (j : Nat) : FZ :=
  R.addF acc (R.mulF (R.quant (nu.wt j)) (.f (xs j)))

theorem step_w0 {nu : Neuron} {xs : Nat → Flt} {acc : FZ} {j : Nat} (h : nu.wt j = 0)
    (ha : acc.wf p E) : stepF R nu xs acc j = acc := by
  unfold stepF; rw [h, quant_zero, mulF_zero, addF_zero R ha]

theorem step_w1 {nu : Neuron} {xs : Nat → Flt} {acc : FZ} {j : Nat} (h : nu.wt j = 1)
    (hx : (xs j).wf p E) : stepF R nu xs acc j = R.addF acc (.f (xs j)) := by
  unfold stepF; rw [h, quant_one, mulF_one R hx]

end Exact

/-! ## The fold, in any column order -/

theorem fold_two {α : Type} (stp : α → Nat → α) (g : Bool → Bool → α) (v w : Nat)
    (hs : ∀ a b j, (j = v → a = false) → (j = w → b = false) →
      stp (g a b) j = g (a || decide (j = v)) (b || decide (j = w))) :
    ∀ L : List Nat, L.Nodup → ∀ a b, (a = true → v ∉ L) → (b = true → w ∉ L) →
      L.foldl stp (g a b) = g (a || decide (v ∈ L)) (b || decide (w ∈ L)) := by
  intro L
  induction L with
  | nil => intro _ a b _ _; simp
  | cons j L ih =>
    intro hnd a b ha hb
    have hjL : j ∉ L := (List.nodup_cons.mp hnd).1
    rw [List.foldl_cons, hs a b j (fun h => by cases a <;> simp_all)
      (fun h => by cases b <;> simp_all)]
    rw [ih (List.nodup_cons.mp hnd).2 _ _ (fun h => by cases a <;> simp_all)
      (fun h => by cases b <;> simp_all)]
    congr 1
    · cases a <;> by_cases hv : v = j <;> simp_all [eq_comm]
    · cases b <;> by_cases hw : w = j <;> simp_all [eq_comm]

section Neurons
variable {p E : Nat} (R : PaperArith p E)

theorem relu_pos {x : Flt} (h : x.s = false) : reluF (.f x) = .f x := by simp [reluF, h]

theorem paper_copy (L : List Nat) (hL : L.Nodup) (v : Nat) (hvL : v ∈ L) (xs : Nat → Flt)
    (hs : (xs v).s = false) (hw : (xs v).wf p E) :
    paperNeuron R L (.copy v) xs = .f (xs v) := by
  have hw' : (FZ.f (xs v)).wf p E := hw
  let g : Bool → Bool → FZ := fun a b => if (a || b) = true then .f (xs v) else .zero
  have gwf : ∀ a b, (g a b).wf p E := by
    intro a b; simp only [g]; split
    · exact hw
    · trivial
  have key := fold_two (stepF R (.copy v) xs) g v v (by
    intro a b j ha hb
    by_cases hj : j = v
    · subst hj
      rw [ha rfl, hb rfl, step_w1 R (by simp [Neuron.wt]) hw]
      simp only [g]
      simp [zero_addF R hw']
    · rw [step_w0 R (by simp [Neuron.wt, hj]) (gwf a b)]
      simp [hj]) L hL false false (by simp) (by simp)
  unfold paperNeuron
  rw [quant_zero]
  have h0 : (FZ.zero : FZ) = g false false := rfl
  rw [h0]
  change (reluF (R.addF (L.foldl (stepF R (.copy v) xs) (g false false)) (R.quant 0))) = _
  rw [key, quant_zero]
  simp only [g, hvL, decide_true, Bool.or_true, if_true]
  rw [addF_zero R hw', relu_pos hs]

theorem paper_add (L : List Nat) (hL : L.Nodup) (v w : Nat) (hvw : v ≠ w) (hvL : v ∈ L)
    (hwL : w ∈ L) (xs : Nat → Flt) (hsv : (xs v).s = false) (hsw : (xs w).s = false)
    (hv : (xs v).wf p E) (hw : (xs w).wf p E) (z : Flt) (hsz : z.s = false) (hz : z.wf p E)
    (hval : val p z = val p (xs v) + val p (xs w)) :
    paperNeuron R L (.add v w) xs = .f z := by
  have hv' : (FZ.f (xs v)).wf p E := hv
  have hw' : (FZ.f (xs w)).wf p E := hw
  have hz' : (FZ.f z).wf p E := hz
  let g : Bool → Bool → FZ := fun a b => match a, b with
    | false, false => .zero
    | true, false => .f (xs v)
    | false, true => .f (xs w)
    | true, true => .f z
  have gwf : ∀ a b, (g a b).wf p E := by
    intro a b; cases a <;> cases b
    · trivial
    · exact hw
    · exact hv
    · exact hz
  have key := fold_two (stepF R (.add v w) xs) g v w (by
    intro a b j ha hb
    by_cases hj : j = v
    · subst hj
      have hwj : j ≠ w := hvw
      rw [ha rfl, step_w1 R (by simp [Neuron.wt, hwj]) hv]
      cases b
      · simp [g, hwj, zero_addF R hv']
      · simp only [g, hwj, decide_true, decide_false, Bool.or_true, Bool.or_false]
        exact addF_pos R hsw hsv hsz hz (by rw [hval, Nat.add_comm])
    · by_cases hj' : j = w
      · subst hj'
        rw [hb rfl, step_w1 R (by simp [Neuron.wt, hj]) hw]
        cases a
        · simp [g, hj, zero_addF R hw']
        · simp only [g, hj, decide_true, decide_false, Bool.or_true, Bool.or_false]
          exact addF_pos R hsv hsw hsz hz hval
      · rw [step_w0 R (by simp [Neuron.wt, hj, hj']) (gwf a b)]
        simp [hj, hj']) L hL false false (by simp) (by simp)
  unfold paperNeuron
  rw [quant_zero]
  have h0 : (FZ.zero : FZ) = g false false := rfl
  rw [h0]
  change (reluF (R.addF (L.foldl (stepF R (.add v w) xs) (g false false)) (R.quant 0))) = _
  rw [key, quant_zero]
  simp only [g, hvL, hwL, decide_true, Bool.or_true]
  rw [addF_zero R hz', relu_pos hsz]

end Neurons

/-! ## Per-neuron `Arith` realising a paper neuron -/

theorem val_lt_of_e_lt {p : Nat} {x y : Flt} (hx : x.k < 2 ^ p) (h : x.e < y.e) :
    val p x < val p y := by
  unfold val
  have h1 : 2 ^ x.e * (2 ^ p + x.k) < 2 ^ x.e * (2 * 2 ^ p) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  have h2 : 2 ^ x.e * 2 ≤ 2 ^ y.e := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) h
  have h3 : 2 ^ x.e * (2 * 2 ^ p) ≤ 2 ^ y.e * 2 ^ p := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h2
  have h4 : 2 ^ y.e * 2 ^ p ≤ 2 ^ y.e * (2 ^ p + y.k) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  omega

/-- `val` determines exponent and mantissa of a float. -/
theorem val_inj {p : Nat} {x y : Flt} (hx : x.k < 2 ^ p) (hy : y.k < 2 ^ p)
    (h : val p x = val p y) : x.e = y.e ∧ x.k = y.k := by
  have he : x.e = y.e := by
    rcases Nat.lt_trichotomy x.e y.e with hl | he | hg
    · have := val_lt_of_e_lt hx hl; omega
    · exact he
    · have := val_lt_of_e_lt hy hg; omega
  refine ⟨he, ?_⟩
  unfold val at h
  rw [he] at h
  have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos y.e) h
  omega

/-- The exact sum when it is a representable positive float (arbitrary otherwise). -/
noncomputable def exactAdd (p E : Nat) (x y : Flt) : Flt :=
  open Classical in
  if h : ∃ z : Flt, z.s = false ∧ z.wf p E ∧ val p z = val p x + val p y then Classical.choose h
  else x

theorem exactAdd_exact {p E : Nat} : ∀ x y z : Flt, x.s = false → y.s = false → z.s = false →
    z.wf p E → val p z = val p x + val p y → exactAdd p E x y = z := by
  intro x y z _ _ hz hzw h
  have hex : ∃ z : Flt, z.s = false ∧ z.wf p E ∧ val p z = val p x + val p y := ⟨z, hz, hzw, h⟩
  unfold exactAdd
  rw [dite_cond_eq_true (eq_true hex)]
  obtain ⟨hs, hw, hv⟩ := Classical.choose_spec hex
  obtain ⟨he, hk⟩ := val_inj hw.2 hzw.2 (by rw [hv, h])
  cases hc : Classical.choose hex
  cases z
  simp_all

section Arith
variable {p E : Nat}

noncomputable def mkCopyA (x0 o : Flt) (h : x0.s = false → x0.wf p E → o = x0) : Arith p E where
  addR := exactAdd p E
  copyR := fun x => if x = x0 then o else x
  add_exact := exactAdd_exact
  copy_exact := by
    intro x hs hw
    by_cases hx : x = x0
    · subst hx; simp [h hs hw]
    · simp [hx]

noncomputable def mkAddA (x0 y0 o : Flt) (h : ∀ z : Flt, x0.s = false → y0.s = false →
    z.s = false → z.wf p E → val p z = val p x0 + val p y0 → o = z) : Arith p E where
  addR := fun x y => if x = x0 ∧ y = y0 then o else exactAdd p E x y
  copyR := fun x => x
  add_exact := by
    intro x y z hx hy hz hzw hv
    by_cases hxy : x = x0 ∧ y = y0
    · obtain ⟨rfl, rfl⟩ := hxy; simp [h z hx hy hz hzw hv]
    · simp only [hxy, if_false]; exact exactAdd_exact x y z hx hy hz hzw hv
  copy_exact := fun _ _ _ => rfl

end Arith


theorem netFn_args (T M v : Nat) (hM : 2 ≤ M) (hv : v < 7 + 3 * T + M + M + 3 + 2 * T) :
    (∃ u, netFn T M v = .copy u ∧ u < 7 + 3 * T + M) ∨
    (∃ a b, netFn T M v = .add a b ∧ a < 7 + 3 * T + M ∧ b < 7 + 3 * T + M ∧ a ≠ b) := by
  unfold netFn
  repeat' split
  all_goals first
    | (left; exact ⟨_, rfl, by omega⟩)
    | (right; exact ⟨_, _, rfl, by omega, by omega, by omega⟩)

theorem word_toFlt (p E : Nat) (z : FZ) (i : Nat) : z.word p E i = bit p E z.toFlt i := by
  cases z with
  | f x => rfl
  | zero =>
    simp only [FZ.word, FZ.toFlt, bit, Nat.zero_testBit]
    split <;> (try split) <;> (try split) <;> rfl

/-- Every paper neuron is realised by some (neuron-specific) `Arith`. -/
theorem paper_hout {p E T M : Nat} (R : PaperArith p E) (ord : Nat → List Nat) (xs : Nat → Flt)
    (hM : 2 ≤ M)
    (hord : ∀ v, (ord v).Perm (List.range (7 + 3 * T + M)))
    (hwf : ∀ v, v < 7 + 3 * T + M → (xs v).wf p E)
    (hsgn : ∀ v, v < 7 + 3 * T + M → (xs v).s = false) :
    ∀ v, v < 7 + 3 * T + M + M + 3 + 2 * T →
      ∃ A : Arith p E, (paperOutputs R ord (netL T M) xs v).toFlt = (netFn T M v).eval A xs := by
  intro v hv
  have hget : paperOutputs R ord (netL T M) xs v = paperNeuron R (ord v) (netFn T M v) xs := by
    unfold paperOutputs netL
    rw [List.getElem?_map, List.getElem?_range hv]
    rfl
  have hnd : (ord v).Nodup := (hord v).nodup_iff.mpr List.nodup_range
  have hmem : ∀ u, u < 7 + 3 * T + M → u ∈ ord v := fun u hu =>
    (hord v).mem_iff.mpr (List.mem_range.mpr hu)
  rw [hget]
  rcases netFn_args T M v hM hv with ⟨u, hu, hud⟩ | ⟨a, b, hab, ha, hb, hne⟩
  · rw [hu]
    refine ⟨mkCopyA (xs u) (paperNeuron R (ord v) (.copy u) xs).toFlt (fun hs hw => by
      rw [paper_copy R _ hnd u (hmem u hud) xs hs hw]; rfl), ?_⟩
    simp [Neuron.eval, mkCopyA]
  · rw [hab]
    refine ⟨mkAddA (xs a) (xs b) (paperNeuron R (ord v) (.add a b) xs).toFlt
      (fun z _ _ hz hzw hval => by
      rw [paper_add R _ hnd a b hne (hmem a ha) (hmem b hb) xs (hsgn a ha) (hsgn b hb)
        (hwf a ha) (hwf b hb) z hz hzw hval]; rfl), ?_⟩
    simp [Neuron.eval, mkAddA]

theorem sgn_of {T M : Nat} {ex : Nat → Nat} (xs : Nat → Flt)
    (hJ : xs 0 = ⟨false, 0, 0⟩)
    (hfree : ∀ u, u < 6 + 3 * T → (xs (u + 1)).s = false ∧ (xs (u + 1)).e = 0)
    (hX : ∀ i, i < M → xs (7 + 3 * T + i) = ⟨false, ex i, 0⟩) :
    ∀ v, v < 7 + 3 * T + M → (xs v).s = false := by
  intro v hv
  by_cases h0 : v = 0
  · subst h0; rw [hJ]
  by_cases h1 : v < 7 + 3 * T
  · have := hfree (v - 1) (by omega)
    rw [show v - 1 + 1 = v by omega] at this
    exact this.1
  · have := hX (v - (7 + 3 * T)) (by omega)
    rw [show 7 + 3 * T + (v - (7 + 3 * T)) = v by omega] at this
    rw [this]

theorem main_gen_paper {p W N E T M : Nat} {H V : Nat → Nat → Bool} {init : List Nat}
    {ex : Nat → Nat} (R : PaperArith p E) (ord : Nat → List Nat)
    (hord : ∀ v, (ord v).Perm (List.range (7 + 3 * T + M)))
    (hW : 1 ≤ W) (hN : N = W * W) (hp : p = N + W) (hpE : p < 2 ^ E)
    (hM : M = init.length + 4) (hm : init.length ≤ W) (hT : ∀ t ∈ init, t < T)
    (hex0 : ex 0 = 1) (hex1 : ex 1 = W) (hex2 : ex 2 = N) (hex3 : ex 3 = p)
    (hexc : ∀ c, ex (4 + c) = c + 1) :
    (∃ xs : Nat → Flt, (∀ v, v < 7 + 3 * T + M → (xs v).wf p E) ∧
      (phi1F T M E ex).holds (1 + E + p) (fun v i => bit p E (xs v) i) ∧
      (phi2F T E (7 + 3 * T + M) (7 + 3 * T + M + M) H V init).holds (1 + E + p)
        (fun v i => (paperOutputs R ord (netL T M) xs v).word p E i)) ↔ SolvW W T H V init := by
  simp only [word_toFlt]
  have hM2 : 2 ≤ M := by omega
  have hexE : ∀ i, i < M → ex i < 2 ^ E := by
    intro i hi
    have hNW : W ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left W hW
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
    have g := (phi2_iff_out _ xs hW hN hp hpE hM hm hT hex0 hex1 hex2 hex3 hexc hwf hJ hfree hX
      (paper_hout R ord xs hM2 hord hwf (sgn_of xs hJ hfree hX))).mp h2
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
    apply (phi2_iff_out _ xs hW hN hp hpE hM hm hT hex0 hex1 hex2 hex3 hexc hwf hJ hfree hX
      (paper_hout R ord xs hM2 hord hwf (sgn_of xs hJ hfree hX))).mpr
    rw [hF]
    exact complete_good hW hN hp hm hτ hinit hH hV

/-- **Paper semantics, any summation order.** Each neuron may sum its columns in its own order
(any permutation of the `d` input columns). -/
theorem reduction_correct_paper_ord (I : TilingInst) (hI : I.wf)
    (R : PaperArith (reduce I).p (reduce I).E) (ord : Nat → List Nat)
    (hord : ∀ v, (ord v).Perm (List.range (reduce I).d)) :
    (reduce I).SatPaperOrd R ord ↔ I.Solvable :=
  main_gen_paper (W := 2 ^ I.n) (N := 4 ^ I.n) (M := I.init.length + 4) (ex := mkExp I.n)
    (T := I.T) (H := I.H) (V := I.V) (init := I.init) R ord hord
    Nat.one_le_two_pow (four_pow I.n) rfl (p_lt_two_pow_E I.n) rfl hI.1 hI.2
    (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp, reduce])
    (mkExp_add4 I.n)

/-- **Paper semantics.** The paper's quantised-FNN semantics (standard left fold). -/
theorem reduction_correct_paper (I : TilingInst) (hI : I.wf)
    (R : PaperArith (reduce I).p (reduce I).E) :
    (reduce I).SatPaper R ↔ I.Solvable :=
  reduction_correct_paper_ord I hI R _ (fun _ => List.Perm.refl _)

end QFnnReach

#print axioms QFnnReach.reduction_correct_paper
#print axioms QFnnReach.reduction_correct_paper_ord
